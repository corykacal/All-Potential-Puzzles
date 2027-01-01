"""Prescribe all pairwise monotone solution spaces on one set of controls.

Input: JSON with "anchors" (maximal allowed groups of station indices),
"size" (switches per station) and "missions" (triples [i,j,facets] for
i<j). All indices are one-based. No paths on disk are written.
"""
import argparse
from itertools import combinations
import json
from pathlib import Path

if __package__:
    from . import face_lift
else:
    import face_lift


EXAMPLE = dict(anchors=[[1, 2, 3]], size=7, missions=[
    [1, 2, [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]],
    [1, 3, [[1, 2], [2, 3], [1, 3], [4, 5], [5, 6]]],
    [2, 3, [[1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [5], [6]]],
])


def ordered(sets):
    return sorted((sorted(s) for s in sets), key=lambda row: (len(row), row))


def parse(rows):
    if not isinstance(rows, list) or not rows:
        raise ValueError("Supply a nonempty list of nonempty faces.")
    for row in rows:
        if (not isinstance(row, list) or not row or
                any(type(i) is not int or i <= 0 for i in row) or len(set(row)) != len(row)):
            raise ValueError("Use distinct positive indices within each face.")
    return {frozenset(row) for row in rows}


def build(data):
    """Return blocks and generating faces. A redundant face does not affect play."""
    base, size = parse(data["anchors"]), data["size"]
    ids = sorted(set().union(*base))
    if (ids != list(range(1, len(ids)+1)) or len(ids) < 3 or
            type(size) is not int or size < 2):
        raise ValueError("Use consecutive stations from 1, at least three, and size >= 2.")
    pairs = set(combinations(ids, 2))
    targets = {}
    for i, j, rows in data["missions"]:
        if (type(i) is not int or type(j) is not int or (i, j) not in pairs or
                (i, j) in targets):
            raise ValueError("Supply one mission per pair of distinct stations, lower index first.")
        targets[i, j] = parse(rows)
        if max(max(row) for row in targets[i, j]) >= size:
            raise ValueError("Choose a larger group for this target.")
    if pairs != set(targets):
        raise ValueError("Each station pair needs a mission.")

    groups = {i: tuple(range(1+(i-1)*size, 1+i*size)) for i in ids}
    root = {i: groups[i][0] for i in ids}
    generators = set()
    for f in base:
        for i in f:
            generators.add(frozenset(groups[i]) | {root[j] for j in f if j != i})
    for (i, j), cells in targets.items():
        exterior = {v for f in base if {i, j} <= f for v in f if v not in (i, j)}
        if not exterior:
            raise ValueError(f"Anchor edge {i},{j} must lie in a triangle.")
        apex = root[min(exterior)]
        x = groups[i][1]
        used = set().union(*cells)
        for row in cells:
            generators.add(frozenset({x, apex} | {groups[j][y] for y in row}))
        # Connect a single specified vertex of the target to the contractible axes.
        generators.add(frozenset([x, root[j], groups[j][min(used)], apex]))
        # Any other grid point is just a leaf joined to the first row.
        for z in groups[i][1:]:
            for y in range(1, size):
                if z != x or y not in used:
                    generators.add(frozenset([z, root[i], groups[j][y], apex]))
    return groups, generators


def faces(generators):
    out = {frozenset()}
    for row in generators:
        for size in range(1, len(row)+1):
            out.update(map(frozenset, combinations(row, size)))
    return out


def restrictions(legal):
    """Minimal forbidden sets only. Avoid scanning every subset of the machine."""
    labels = set().union(*legal)
    for face in legal:
        for x in labels:
            if face and x <= max(face):
                continue
            candidate = face | {x}
            if candidate not in legal and all(candidate - {i} in legal for i in face):
                yield candidate


def transfer(groups, i, j):
    """The last old and first new switches are compatible on every pair."""
    if i == j or i not in groups or j not in groups:
        raise ValueError("Select two distinct existing stations.")
    a, b = groups[i], groups[j]
    return ([list(a[:p]) for p in range(len(a), 0, -1)] +
            [[a[0], b[0]]] + [list(b[:p]) for p in range(1, len(b)+1)])


def count_orders(legal, old, new):
    """Every shortest transfer visits exactly the interval on these switches."""
    a, b = frozenset(old), frozenset(new)
    ways = {a: 1}
    for _ in range(len(a)+len(b)):
        layer = {}
        for f, n in ways.items():
            for x in (f & a) | (b - f):
                nxt = f ^ {x}
                if nxt and nxt in legal:
                    layer[nxt] = layer.get(nxt, 0) + n
        ways = layer
    return ways[b]


def generate(data, mode="summary", pair=(1, 2)):
    if mode == "input":
        return data
    groups, generators = build(data)
    if mode == "faces":
        return dict(groups=groups, generating_faces=ordered(generators))
    legal = faces(generators)
    bad = ordered(restrictions(legal))
    model = dict(vertices=sum(map(len, groups.values())), forbidden=bad,
                 route=transfer(groups, *pair))
    if mode == "rules":
        return model
    if mode == "summary":
        return dict(groups=groups, positions=len(legal)-1,
                    forbidden_groups=len(bad),
                    transfers=[dict(start=i, goal=j, flips=len(a)+len(b),
                                    orders=count_orders(legal, a, b))
                               for (i, a), (j, b) in combinations(groups.items(), 2)])
    bank = face_lift.compile_bank(model)
    if mode == "bank":
        return bank
    if mode == "layout":
        return face_lift.triangle.geometry(bank)
    if mode == "moves":
        return face_lift.triangle.lift(bank)
    raise ValueError("Unknown output mode.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("instance", type=Path, nargs="?")
    p.add_argument("--mode", choices=("input", "summary", "faces", "rules", "bank",
                                     "layout", "moves"), default="summary")
    p.add_argument("--pair", nargs=2, type=int, default=(1, 2))
    args = p.parse_args()
    try:
        data = json.loads(args.instance.read_text(encoding="utf8")) if args.instance else EXAMPLE
        print(json.dumps(generate(data, args.mode, args.pair), separators=(",", ":")))
    except (OSError, ValueError, TypeError, KeyError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
