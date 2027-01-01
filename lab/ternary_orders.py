"""Rank-size realizers of simple matroids, via their rank function on bit masks."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations
from math import isqrt


def _prime(p):
    if type(p) is not int or p < 2 or any(p % i == 0 for i in range(2, isqrt(p)+1)):
        raise ValueError("Use a prime field order")


def field_rank(columns, p=3):
    """Make a rank oracle for integer columns over the prime field of order p."""
    _prime(p)
    cols = tuple(tuple(x % p for x in v) for v in columns)
    if not cols or not cols[0] or len({len(v) for v in cols}) != 1:
        raise ValueError("Need nonempty columns of equal lengths")

    @lru_cache(maxsize=8192)
    def rank(mask):
        if not 0 <= mask < 1 << len(cols):
            raise ValueError("Unknown element")
        pivots = {}
        while mask:
            i = (mask & -mask).bit_length()-1
            mask ^= 1 << i
            v = cols[i]
            for j in range(len(v)):
                x = v[j]
                if not x:
                    continue
                if j not in pivots:
                    inv = pow(x, -1, p)
                    pivots[j] = tuple(t*inv % p for t in v)
                    break
                v = tuple((a-x*b) % p for a, b in zip(v, pivots[j]))
        return len(pivots)
    return rank


def _bits(labels):
    return sum(1 << x for x in labels)


def _ties(group, support, basis_mask, d, rank):
    """Return the forced split structure of a repeated maximal support."""
    splits = {}
    fixed = min(support)
    for x, y in combinations(group, 2):
        def separate(i, j):
            return rank((basis_mask ^ (1 << i) ^ (1 << j)) | (1 << x) | (1 << y)) == d

        split = frozenset(i for i in support if i != fixed and separate(i, fixed))
        if not split or any(separate(i, j) != ((i in split) != (j in split))
                            for i, j in combinations(support, 2)):
            return None
        splits[x, y] = split

    first = group[0]
    side = splits[first, group[1]]
    if all(s == side for s in splits.values()):
        return ("line", group, (side,))
    # Orient one split toward its side avoiding the fixed coordinate. The
    # other sides must be nested with it, determining their orientations.
    chain = []
    for y in group[1:]:
        s = splits[first, y]
        chain.append((s if s & side else support-s, y))
    chain.sort(key=lambda item: len(item[0]))
    if any(not a < b for (a, _), (b, _) in zip(chain, chain[1:])):
        return None
    for (a, x), (b, y) in combinations(chain, 2):
        delta = b-a
        if splits[min(x, y), max(x, y)] not in (delta, support-delta):
            return None
    return ("cycle", tuple(y for _, y in chain)+(first,), tuple(s for s, _ in chain))


def _structure(n, rank, basis):
    d = len(basis)
    mask = _bits(basis)
    supports = tuple(frozenset(i for i in basis
                               if rank((mask ^ (1 << i)) | (1 << x)) == d)
                     for x in range(n))
    groups = {}
    for x, support in enumerate(supports):
        groups.setdefault(support, []).append(x)
    for f, g in combinations(groups, 2):
        if not f & g:
            continue
        if g < f:
            f, g = g, f
        if not f < g or len(groups[f]) != 1:
            return None
        small = groups[f][0]
        flat = (mask ^ _bits(f)) | (1 << small)
        if any(rank(flat | (1 << x)) != d-len(f)+1 for x in groups[g]):
            return None
    ties = {}
    for s, group in groups.items():
        if len(group) > 1:
            ties[s] = _ties(tuple(group), s, mask, d, rank)
            if ties[s] is None:
                return None
    return supports, ties


def _input(n, rank, basis):
    if type(n) is not int or n < 1:
        raise ValueError("Need a nonempty ground set")
    if any(rank(1 << i) != 1 for i in range(n)) or any(
            rank((1 << i) | (1 << j)) != 2 for i, j in combinations(range(n), 2)):
        raise ValueError("The matroid must be simple")
    d = rank((1 << n)-1)
    if basis is not None:
        if (len(basis) != d or len(set(basis)) != d or
                not set(basis) <= set(range(n)) or rank(_bits(basis)) != d):
            raise ValueError("Invalid basis")
    return d


def orders(n, rank, basis=None):
    """Return d total orders or None. A supplied basis fixes the leading elements."""
    d = _input(n, rank, basis)
    candidates = (tuple(basis),) if basis is not None else combinations(range(n), d)
    for b in candidates:
        if rank(_bits(b)) != d:
            continue
        data = _structure(n, rank, b)
        if data is None:
            continue
        supports, ties = data
        rows = []
        for i in b:
            priority = {}
            for s, (kind, group, cuts) in ties.items():
                if i not in s:
                    continue
                if kind == "line":
                    order = group if i in cuts[0] else group[::-1]
                else:
                    j = next((j for j, cut in enumerate(cuts) if i in cut), len(cuts))
                    order = group[j:]+group[:j]
                priority.update({v: j for j, v in enumerate(order)})
            rows.append(tuple(sorted(range(n), key=lambda x: (
                i not in supports[x], len(supports[x]), priority.get(x, 0)))))
        return tuple(rows)
    return None


def normal_form(n, rank, basis, p=3):
    """Reconstruct all subset ranks over F_p from the local tests, when possible."""
    _prime(p)
    _input(n, rank, basis)
    data = _structure(n, rank, basis)
    if data is None:
        raise ValueError("This basis does not admit rank-many orders")
    supports, ties = data
    cols = [tuple(int(i in s) for i in basis) for s in supports]
    for s, (kind, group, cuts) in ties.items():
        if p < 3 or (kind == "line" and p <= len(group)):
            raise ValueError("Field too small for this matroid")
        for j, v in enumerate(group):
            if kind == "line":
                side, coeff = cuts[0], j+1
            else:
                side, coeff = cuts[j] if j < len(cuts) else (), 2
            cols[v] = tuple(coeff if i in side else int(i in s) for i in basis)
    return tuple(cols)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("columns", nargs="*", help="one comma-separated column per argument")
    parser.add_argument("--prime", type=int, default=3)
    parser.add_argument("--basis", help="comma-separated zero-based column indices")
    args = parser.parse_args()
    cols = args.columns or ["1,0,0", "0,1,0", "0,0,1", "1,1,1", "2,1,1", "2,2,1"]
    oracle = field_rank([tuple(map(int, v.split(","))) for v in cols], args.prime)
    leaders = tuple(map(int, args.basis.split(","))) if args.basis else None
    result = orders(len(cols), oracle, leaders)
    print("Rank", oracle((1 << len(cols))-1))
    if result:
        for row in result:
            print(*row)
    elif leaders:
        print("No rank-sized realizer with those leaders")
    else:
        print("Order dimension exceeds rank")
