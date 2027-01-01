"""Minimize adjustable additive tests at finite resolution. Exact small search."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod

if __package__:
    from .face_meters import Solid
else:
    from face_meters import Solid


def ticks(chain):
    """Smallest integer row separating each listed principal upset."""
    row = {}
    for i in reversed(range(len(chain))):
        lower = chain[i-1] if i else 0
        if not 0 <= lower < chain[i] or lower & chain[i] != lower:
            raise ValueError("Expected strictly increasing nonempty masks")
        block = chain[i] ^ lower
        value = 1 + sum(row.values())
        for j in range(block.bit_length()):
            if block >> j & 1:
                row[j] = value
    return row


def partition(n, positions, total):
    """Exhaust chains of nonempty subsets using a rank relaxation for pruning."""
    if any(type(x) is not int for x in (n, positions, total)) or n < 1 or positions < 2 or total < n:
        raise ValueError("Need n >= 1, at least two settings, and a span of at least n")
    depth = min(n, positions-1, (total+1).bit_length()-1)
    profiles = [[] for _ in range(n+1)]
    for k in range(depth, 0, -1):
        for p in combinations(range(1, n+1), k):
            if prod(1+b-a for a, b in zip((0,)+p, p)) <= total+1:
                profiles[p[-1]].append(p)

    def consume(counts, p):
        return tuple(c-(i in p) for i, c in enumerate(counts))

    @lru_cache(maxsize=16384)
    def rank_bound(counts):
        if not any(counts):
            return 0
        highest = max(i for i, c in enumerate(counts) if c)
        best = sum(counts)
        bound = max(max(counts), (best+depth-1)//depth)
        for p in profiles[highest]:
            if best == bound:
                break
            if all(counts[i] for i in p):
                best = min(best, 1+rank_bound(consume(counts, p)))
        return best

    def nested(pool, top, sizes):
        if not sizes:
            yield (top,)
            return
        for smaller in pool[sizes[-1]]:
            if smaller & top == smaller:
                for chain in nested(pool, smaller, sizes[:-1]):
                    yield chain+(top,)

    @lru_cache(maxsize=16384)
    def cover(pool, budget):
        counts = tuple(map(len, pool))
        if not any(counts):
            return ()
        highest = max(i for i, c in enumerate(counts) if c)
        top = pool[highest][-1]
        for p in profiles[highest]:
            if any(not counts[i] for i in p):
                continue
            if rank_bound(consume(counts, p)) >= budget:
                continue
            for chain in nested(pool, top, p[:-1]):
                rest = list(pool)
                for mask in chain:
                    i = mask.bit_count()
                    rest[i] = tuple(v for v in pool[i] if v != mask)
                sub = cover(tuple(rest), budget-1)
                if sub is not None:
                    return (chain,)+sub
        return None

    initial = [[] for _ in range(n+1)]
    for f in range(1, 1 << n):
        initial[f.bit_count()].append(f)
    pool = tuple(map(tuple, initial))
    try:
        for size in range(rank_bound(tuple(map(len, pool))), 1 << n):
            result = cover(pool, size)
            if result is not None:
                return result
        raise AssertionError("Singleton chains are feasible")
    finally:
        cover.cache_clear()
        rank_bound.cache_clear()


def apparatus(n, plan):
    """Normalize each row by its largest tick to fit the unit slot rise."""
    rows = []
    for chain in plan:
        row = ticks(chain)
        rows.append({i: F(w, max(row.values())) for i, w in row.items()})
    return Solid(n, tuple(rows))


def settings(board, plan, facets):
    """Choose one of len(chain)+1 possible positions per reading."""
    facets = tuple(facets)
    if any(type(f) is not int or not 0 < f < 1 << board.n for f in facets):
        raise ValueError("Facets must be nonempty masks on the ground set")
    limits = []
    for row, chain in zip(board.groups, plan, strict=True):
        for f in chain:
            if not any(f & q == f for q in facets):
                limits.append(sum(w for i, w in row.items() if f >> i & 1)-min(row.values()))
                break
        else:
            limits.append(sum(row.values()))
    return board.limits(limits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("positions", type=int)
    parser.add_argument("total", type=int)
    parser.add_argument("facets", nargs="*", type=int)
    args = parser.parse_args()
    chains = partition(args.n, args.positions, args.total)
    device = apparatus(args.n, chains)
    print("adjustable readings", len(chains))
    for c in chains:
        print("masks", c, "ticks", [ticks(c).get(i, 0) for i in range(args.n)])
    print("caps", *settings(device, chains, args.facets))
