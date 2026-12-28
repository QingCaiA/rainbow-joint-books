"""Use only the nine package paths. If Fin.Tuple.Sort is missing, build it privately."""
from pathlib import Path
import shutil,os,hashlib
def prepare(paths,job,env,opts,run,note):
    mod=Path("Mathlib/Data/Fin/Tuple/Sort.lean")
    base=paths[0]
    assert (base/"Mathlib").is_dir()
    if (base/mod.with_suffix(".olean")).exists():
        note("Using complete prebuilt Mathlib including Mathlib.Data.Fin.Tuple.Sort")
        return paths
    src=base.parents[3]
    out=job/'external'
    note("Preparing a private copy of Mathlib oleans; the shared compiled library lacks Fin.Tuple.Sort.")
    for p in (base/'Mathlib').rglob("*.olean"):
        q=out/p.relative_to(base)
        q.parent.mkdir(parents=True,exist_ok=True)
        if not q.exists():shutil.copyfile(p,q)
    env["LEAN_PATH"]=os.pathsep.join(map(str,[out,*paths[1:]]))
    def build(f):
        import re
        obj=out/f.with_suffix('.olean')
        if obj.exists():return
        for n in re.findall(r"^import (Mathlib\.[\w.]+)",(src/f).read_text(encoding='utf8'),re.M):
            build(Path(n.replace('.','/')+'.lean'))
        obj.parent.mkdir(parents=True,exist_ok=True)
        note("Private external source "+hashlib.sha256((src/f).read_bytes()).hexdigest()+"  "+f.as_posix())
        run([*opts,"-o",obj,f],cwd=src)
        note("Private external object "+hashlib.sha256(obj.read_bytes()).hexdigest()+"  "+f.with_suffix(".olean").as_posix())
    build(mod)
    return [out,*paths[1:]]
