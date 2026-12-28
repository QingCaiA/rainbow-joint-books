"""Rebuild into an empty directory, audit all declarations and replay the kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from localdep import prepare

os.chdir(Path(__file__).resolve().parent)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--packages", type=Path, default=Path(".lake/packages"),
                 help="directory containing the nine pinned Lake packages")
cli.add_argument("--record", action="store_true", help="write verification/check.txt on success")
args = cli.parse_args()
env = dict(os.environ, LEAN_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0")
log = []
build_path = "$BUILD"


def note(line):
    log.append(line)
    print(line, flush=True)


def run(cmd, cwd=None):
    note("COMMAND " + " ".join(map(str,cmd)).replace(str(build_path),"$BUILD"))
    res = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    note(f"EXIT {res.returncode}")
    text = res.stdout.rstrip()
    if text:
        note(text)
    if res.returncode or any(w in text for w in ("PANIC", "uncaught exception", "error:", "warning:")):
        raise SystemExit("Command failed: " + " ".join(map(str, cmd)))
    return text


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    fixed = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "Replay.lean",
             "Audit.lean", "Rainbow.lean", "verify.py", "localdep.py", "windows_limit.py",
             "verification/parents.sha256", "Closure.lean"]
    paths = [Path(s) for s in fixed] + sorted(Path("Rainbow").glob("*.lean"))
    return {p.as_posix(): sha(p) for p in paths}


def proof_files():
    return {p.stem if p.parent == Path(".") else "Rainbow." + p.stem: p
            for p in [Path("Rainbow.lean"), *sorted(Path("Rainbow").glob("*.lean"))]}


def order(files,root="Rainbow"):
    seen, done = set(), []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        src = files[name].read_text(encoding="utf-8")
        if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|"
                     r"ofReduce\w*|implemented_by|extern|run_tac|run_cmd|"
                     r"proof_wanted|implementedBy|trustCompiler)\b", src):
            raise SystemExit("Unexpected construct in " + name)
        for dep in re.findall(r"^import (Rainbow\.\w+)", src, re.M):
            visit(dep)
        done.append(name)

    visit(root)
    if root=="Rainbow" and seen != set(files):
        raise SystemExit("Unreachable sources: " + str(set(files) - seen))
    return done


def public(files):
    # Public, explicitly named theorem and lemma commands, in source order.
    for path in files.values():
        scope = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            elif line.startswith("end ") and scope and line.split()[1] not in ("Grid", "Padding"):
                scope.pop()
            decl = re.match(r"^(?:@\[simp\] )?(?:theorem|lemma) (\S+)", line)
            if decl:
                yield ".".join([*scope, decl[1]])


pins = inputs()
baseline = dict((b,a) for a,b in (s.split("  ") for s in Path("verification/parents.sha256").read_text(encoding='utf8').splitlines()))
if len(baseline)!=119 or any(pins[n]!=baseline[n] for n in baseline):
    raise SystemExit("Parent modules or pins changed")
note("PASS 113 pinned parent proof modules plus replay, three pins, local dependency and job helpers")
note("$ lean --version")
version = run(["lean", "--version"])
if "version 4.19.0," not in version or "6caaee842e94" not in version:
    raise SystemExit("Use the pinned Lean release")
paths = []
note("Checking git rev-parse HEAD and git status --porcelain --untracked-files=no")
for pkg in json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
    folder = (args.packages / pkg["name"]).resolve()
    note(pkg["name"])
    if run(["git", "rev-parse", "HEAD"], folder) != pkg["rev"]:
        raise SystemExit("Dependency revision mismatch")
    if run(["git", "status", "--porcelain", "--untracked-files=no"], folder):
        raise SystemExit("Modified dependency")
    lib = folder / ".lake/build/lib/lean"
    if pkg['name']=='Cli' and not lib.is_dir():
        note('Cli revision checked, no local compiled directory. Omitted from search path. Any missing import fails compilation.')
    else:
        paths.append(lib)
opts = ["lean", "-j1", "-DwarningAsError=true"]
with tempfile.TemporaryDirectory(prefix="five-",dir=os.getenv("FIVE_WORK")) as tmp:
    build_path = tmp
    paths = prepare(paths,Path(tmp),env,opts,run,note)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp, *paths]))
    note(f'LEAN_PATH is a fresh build directory followed by {len(paths)} existing external roots (Mathlib privately supplemented if needed).')
    files = proof_files()
    def build(name):
        src = files[name]
        out = src.with_suffix(".olean")
        (tmp / out).parent.mkdir(exist_ok=True)
        note("$ " + " ".join(opts) + " -o $BUILD/" + out.as_posix() + " " + src.as_posix())
        run([*opts, "-o", tmp / out, src])
    initial = pins
    modules=order(files)
    if not all("Rainbow."+Path(n).stem in modules for n in baseline if n.startswith("Rainbow/")):
        raise SystemExit("Missing parent dependency")
    if any(not x.is_dir() for x in paths) or any((x/"Rainbow").exists() or (x/"Rainbow.olean").exists() for x in paths):
        raise SystemExit("External paths missing or project collision")
    theorems = list(public(files))
    audit = Path("Audit.lean").read_text(encoding="utf-8")
    if not theorems or sorted(theorems) != sorted(re.findall(r"^#print axioms (\S+)", audit, re.M)):
        raise SystemExit("Audit.lean does not cover the current theorem list")
    note("Source checks passed for %d modules and %d named public theorems and lemmas."
         % (len(modules), len(theorems)))
    for name in modules:
        build(name)
        note("OBJECT " + sha(Path(tmp)/files[name].with_suffix(".olean")) + " " + name)
    note("PASS fresh compilation")
    note("$ " + " ".join(opts) + " Audit.lean")
    text = run([*opts, "Audit.lean"])
    check = re.search(r"PASS transitive axiom audit for (\d+) declarations", text)
    if not check or any("'" + t + "'" not in text for t in theorems):
        raise SystemExit("Incomplete audit")
    closure = run([*opts, "--run", "Closure.lean"])
    full = re.search(r"PASS full closure physical=(\d+) distinct=(\d+) visited=(\d+)",closure)
    if not full or full[2] != check[1]:
        raise SystemExit("Incomplete dependency traversal")
    note("$ " + " ".join(opts) + " --run Replay.lean")
    replay = run([*opts, "--run", "Replay.lean"])
    records=re.findall(r"^(Rainbow[.\w]*)  (\d+) declarations$",replay,re.M)
    if sorted(n for n,_ in records)!=sorted(modules) or sum(int(n) for _,n in records)!=int(full[1]):
        raise SystemExit("Wrong physical count or module set")
    if f"{full[1]} entries, {int(full[1])-int(full[2])} identical repeats" not in replay:
        raise SystemExit("Wrong repeat count")
    if (f"PASS kernel replay, {len(modules)} modules, {check[1]} declarations," not in replay
            or any("\n" + name + "  " not in "\n" + replay for name in modules)):
        raise SystemExit("Incomplete replay")
if initial != inputs():
    raise SystemExit("Inputs changed during verification")
note("SHA-256 of verification inputs")
for path, digest in initial.items():
    note(f"{digest}  {path}")
note("PASS all checks")
if args.record:
    target = Path("verification/check.txt")
    target.parent.mkdir(exist_ok=True)
    target.write_bytes(("\n".join(log) + "\n").encode("utf-8"))
