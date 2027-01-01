"""Winding puzzles. Generate legal contacts by prescribing a projected circuit."""
from itertools import combinations
import argparse
import json
if __package__:
    from . import face_atlas as atlas
else:
    import face_atlas as atlas


def circuit(degree):
    """Return the two cyclic grid coordinates at each three-station vertex."""
    if type(degree) is not int or degree < 0:
        raise ValueError("Degree must be a nonnegative integer.")
    if degree == 0:
        return [(int(u), int(v)) for u, v in "15 25 35 36 37 27 26 16 17".split()]
    if degree == 1:
        return [(int(u), int(v)) for u, v in "15 25 35 36 26 27 37 17 16".split()]
    n = degree+1
    return [(1+(row*degree+step) % n, n+2+row)
            for row in range(n) for step in range(n)]


def stations(degree):
    n = max(3, degree+1)
    return {1: tuple(range(1, n+1)), 2: (n+1,), 3: tuple(range(n+2, 2*n+2))}


def build(degree):
    tour = circuit(degree)
    groups = stations(degree)
    a, b, c = groups.values()
    maximal = {frozenset(a+c), frozenset(b+c)}
    # The degree-zero tour need not cover the entire A cycle.
    for i, j in zip(a, a[1:]+a[:1]):
        maximal.add(frozenset(b+(i,j)))
    for u, v in zip(tour, tour[1:]+tour[:1]):
        maximal.add(frozenset(b+u+v))
    return groups, maximal


def instance(degree, pair=(1, 2)):
    # A and C grow with the degree. The simplex on A+C has 4^(d+1)
    # subsets. List the minimal forbidden groups directly instead.
    groups, maximal = build(degree)
    a, b, c = groups.values()
    mixed = [f - set(b) for f in maximal if b[0] in f and set(a) & f]
    # With B on, any C-only set works, and a set meeting A has size <= 3
    # outside B. Every missing set has a missing subset of size at most 4.
    bad = set()
    for size in (2, 3, 4):
        for keys in combinations(a+c, size):
            s = frozenset(keys)
            if not s.intersection(a) or any(s <= t for t in mixed):
                continue
            if size > 2 and any(s - {k} in bad for k in keys):
                continue
            if size == 4 and any(frozenset(p) in bad for p in combinations(keys, 2)):
                continue
            bad.add(s)
    return dict(vertices=len(a+b+c), forbidden=atlas.ordered(t.union(b) for t in bad),
                route=atlas.transfer(groups, *pair))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("degree", type=int, choices=range(0, 13))
    p.add_argument("--mode", choices=("rules","moves","layout","tour"), default="rules")
    p.add_argument("--pair", nargs=2, type=int, default=(1, 2))
    args = p.parse_args()
    try:
        if args.mode == "tour":
            out = circuit(args.degree)
        else:
            out = instance(args.degree, args.pair)
            if args.mode != "rules":
                bank = atlas.face_lift.compile_bank(out)
                t = atlas.face_lift.triangle
                out = t.lift(bank) if args.mode == "moves" else t.geometry(bank)
        print(json.dumps(out, separators=(",", ":")))
    except ValueError as error:
        p.error(str(error))


if __name__ == "__main__":
    main()
