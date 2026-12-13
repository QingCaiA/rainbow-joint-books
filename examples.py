"""Finite diagnostics only. The Lean proofs never call this script."""
from itertools import combinations
from pathlib import Path

V = set(range(9))
A, B = {0, 1, 2, 6, 8}, {3, 4, 5, 7, 8}


def cone(apex, path):
    return {tuple(sorted(edge)) for edge in
            list(zip(path, path[1:])) + [(apex, x) for x in path]}


def edges(name):
    left = cone(6, [0, 1, 8, 2] if name == "D" else [0, 1, 2, 8])
    right = (cone(7, [3, 4, 5, 8]) if name == "A" else
             cone(8, [3, 4, 5, 7]) if name == "B" else
             {(7, 8)} | {(x, h) for x in (3, 4, 5) for h in (7, 8)})
    return left | right


def adj(E, x):
    return {y for u, v in E for y in (u, v) if y != x and x in (u, v)}


def forest(E, vertices):
    S = set(vertices)
    while S:
        leaves = {x for x in S if len(adj(E, x) & S) < 2}
        if not leaves:
            return False
        S -= leaves
    return True


def check(name):
    E = edges(name)
    assert len(E) == 14 and all(sum({u, v} <= S for u, v in E) == 7 for S in [A, B])
    thick = {(u, v) for u, v in E if len(adj(E, u) & adj(E, v)) >= 2}
    centers = lambda S: {x for x in S if S - {x} <= adj(E, x)}
    def arm(S, T):
        return 8 in centers(T) and bool(centers(T) - {8}) and forest(E, T-{8}) and any(
            forest(E, S-{a}) and (len(T) == 3 or len(adj(E, 8) & (S-{a})) <= 1)
            for a in centers(S) - {8})
    ok = forest(E, V-{8}) or arm(A, B) or arm(B, A)
    print(name, "thick", sorted(thick), "Test", ok)
    assert ok == (name == 'C')
    return E, thick


def finite_orders():
    # Every type string on 7 ordered vertices, with distinct tokens for distinct payments.
    count = 0
    for mask in range(128):
        bit = lambda i: (mask >> i) & 1
        def price(i, j):
            x, y = sorted((i, j))
            return (1, y) if bit(x)*bit(y) else (0, x)
        for u, v in combinations(range(7), 2):
            for a, b in combinations(set(range(7))-{u, v}, 2):
                L = [(u, v), (u, a), (v, a), (u, b), (v, b)]
                if len({price(*e) for e in L}) == 5:
                    assert bit(u) and not bit(v) and price(u, v) == (0, u)
                    count += 1
    print("Ordered rainbow diamonds checked", count)


def picture(data):
    items = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 820 334" width="820" height="334">',
             '<title>One edge exchange between two nine-vertex graphs</title>',
             '<rect width="820" height="334" fill="#f7f8f4" rx="16"/>',
             '<path d="M410 24 V310" stroke="#ccd5d8"/>',
             '<g font-family="Arial, sans-serif" fill="#172e43">']
    for i, name in enumerate("CD"):
        color = ["#08766e", "#b24022"][i]
        E, high = data[name]
        pos = {0:(44,199), 1:(99,199), 2:(154,199), 6:(125,95),
               8:(209,199), 7:(361,199), 3:(285,94), 4:(285,154), 5:(285,259)}
        if i:
            pos.update({1:(110,228), 2:(208,124), 6:(109,95)})
        title = ["C    Superlinear", "D    Linear"][i]
        subtitle = ["Base path   0 – 1 – 2 – 8", "Base path   0 – 1 – 8 – 2"][i]
        items += [f'<g transform="translate({i*410} 0)">',
                  f'<text x="28" y="40" font-size="23" font-weight="bold" fill="{color}">{title}</text>']
        for edge in sorted(E, key=lambda e: e in high):
            (x, y), (a, b) = [pos[t] for t in edge]
            stroke, width = (color, 7) if edge in high else ("#8392a0", 2.5)
            items.append(f'<path d="M{x} {y} L{a} {b}" stroke="{stroke}" stroke-width="{width}"/>')
        for j, (x, y) in pos.items():
            fill, ink = ("#182f46", "white") if j == 8 else ("white", "#172e43")
            items.append(f'<circle cx="{x}" cy="{y}" r="14" stroke="#183149" fill="{fill}" stroke-width="2"/>')
            items.append(f'<text x="{x}" y="{y+5}" font-size="15" fill="{ink}" text-anchor="middle" font-weight="bold">{j}</text>')
        items += [f'<text x="28" y="304" font-size="16">{subtitle}</text>', '</g>']
    items += ['</g>', '</svg>']
    Path(__file__).with_name('exchange.svg').write_bytes(('\n'.join(items)+'\n').encode())


if __name__ == "__main__":
    data = {name: check(name) for name in "ABCD"}
    assert data["C"][0] ^ data["D"][0] == {(1,2),(1,8)}
    finite_orders()
    picture(data)
