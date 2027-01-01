"""Compile a control G and a numbered set into a guided plate puzzle.

G is always the highest-numbered bar. Start with G alone, finish with
all numbers and no G. Constraints on numbered sets apply only with G on.
Print JSON to stdout, using no files as intermediates.
"""
import argparse
from itertools import combinations, product
import json

if __package__:
    from . import face_lift
else:
    import face_lift


def gated(n, forbidden):
    """A transfer shared by both puzzles, with one numbered bar on before release."""
    gate = n + 1
    route = [[gate], [1, gate]] + [list(range(1, i + 1)) for i in range(1, n + 1)]
    return dict(vertices=gate, forbidden=[[*bad, gate] for bad in forbidden], route=route)


def cycles(sizes):
    """While G is on, at most two numbers can be on, then only cycle neighbors."""
    if not sizes or any(type(c) is not int or c < 3 for c in sizes) or sum(sizes) > 127:
        raise ValueError("Use cycle lengths of at least 3 totaling at most 127.")
    edges, triples = set(), []
    n = 0
    for size in sizes:
        ring = list(range(n + 1, n + size + 1))
        edges.update(zip(ring, ring[1:]))
        edges.add((ring[0], ring[-1]))
        if size == 3:
            triples.append(ring)
        n += size
    absent = [p for p in combinations(range(1, n + 1), 2) if p not in edges]
    return gated(n, absent + triples)


def trade(k, parity):
    """k+1 pairs plus an extra vertex above the boundary of all first choices."""
    if type(k) is not int or not 1 <= k <= 12 or parity not in (0, 1):
        raise ValueError("Choose 1 <= k <= 12 and parity 0 or 1.")
    d = k + 1
    extra = 2 * d + 1
    pairs = [(2*i + 1, 2*i + 2) for i in range(d)]
    bad = pairs + [(b, extra) for _, b in pairs]
    for bits in product((0, 1), repeat=d):
        if sum(bits) % 2 != parity:
            bad.append(tuple(pairs[i][bit] for i, bit in enumerate(bits)))
    if parity == 0:  # The all-first face exists but cannot include the cone point.
        bad.append(tuple(a for a, _ in pairs) + (extra,))
    return gated(extra, bad)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--cycles", type=int, nargs="+", metavar="N")
    group.add_argument("--trade", type=int, nargs=2, metavar=("K", "PARITY"))
    p.add_argument("--mode", choices=("input", "bank", "layout", "moves"), default="input")
    args = p.parse_args()
    try:
        data = cycles(args.cycles) if args.cycles else trade(*args.trade)
        result = data
        if args.mode != "input":
            bank = face_lift.compile_bank(data)
            if args.mode == "layout":
                result = face_lift.triangle.geometry(bank)
            elif args.mode == "moves":
                result = face_lift.triangle.lift(bank)
            else:
                result = bank
        print(json.dumps(result, separators=(",", ":")))
    except ValueError as error:
        p.error(str(error))


if __name__ == "__main__":
    main()
