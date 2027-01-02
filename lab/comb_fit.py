"""Exact static fit compiler for opposed, registered, positive-height combs.

Inputs specify desired mating pairs, not prices or motion records.
See research/puzzles/comb_fit.md for assumptions and proof. No external dependencies.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import ceil, floor
import json


def thresholds(tooth_error, gap_error):
    p, q = Fraction(tooth_error), Fraction(gap_error)
    if not (0 <= p < 1 and 0 <= q < 1):
        raise ValueError("Relative errors must be at least zero and less than one.")
    lower, upper = (1-q)/(1+p), (1+q)/(1-p)
    return lower, upper


def grid_bounds(lower, upper, ticks):
    if type(ticks) is not int or ticks < 1:
        raise ValueError("The gap must span a positive integer number of ticks.")
    # Demand strict positive clearance for every intended fit.
    return ceil(lower*ticks)-1, floor(upper*ticks)+1


def levels(lower, upper, n, ticks=None):
    if ticks is not None:
        low, high = grid_bounds(lower, upper, ticks)
        return max(0, min(n, 1 + (low-2)//(high-low)))
    return n if lower == upper else min(n, ceil(lower/(upper-lower)))


def band(r, lower, upper):
    delta = upper - lower
    slack = (lower - (r-1)*delta)/(2*r+1)
    if slack <= 0:
        raise ValueError("Insufficient separation for this many levels.")
    return [slack + i*(delta+2*slack) for i in range(r)]


def _physical(lanes, n, m, lower, upper, ticks):
    left, right = [[] for _ in range(n)], [[] for _ in range(m)]
    for a, b in lanes:
        if ticks is None:
            lengths = band(max(a)+1, lower, upper)
            opposite = list(reversed(lengths))
        else:
            low, high = grid_bounds(lower,upper,ticks)
            lengths = [1+i*(high-low) for i in range(max(a)+1)]
            opposite = [low-x for x in lengths]
        for row, rank in zip(left, a):
            row.append(str(lengths[rank]) if ticks is None else lengths[rank])
        for col, rank in zip(right, b):
            col.append(str(opposite[rank]) if ticks is None else opposite[rank])
    return dict(lanes=len(lanes), gap=ticks or 1, left=left, right=right)


def compile_fit(matrix, tooth_error=0, gap_error=0, ticks=None):
    """Minimum number of independent lanes. Each side must have a partner."""
    if (not isinstance(matrix, (list, tuple)) or not 1 <= len(matrix) <= 7
            or not all(isinstance(s, str) and 1 <= len(s) <= 7 and set(s) <= set("01") for s in matrix)
            or len(set(map(len, matrix))) != 1):
        raise ValueError("Expected a binary table with 1 to 7 rows and columns.")
    n, m = len(matrix), len(matrix[0])
    if any("1" not in s for s in matrix) or any("1" not in col for col in zip(*matrix)):
        raise ValueError("Every left and right piece must have a partner.")
    lo, hi = thresholds(tooth_error, gap_error)
    zeros = [(i,j) for i, row in enumerate(matrix) for j,v in enumerate(row) if v == "0"]
    height = levels(lo, hi, min(n,m), ticks)
    if not zeros:
        return _physical([], n, m, lo, hi, ticks)
    if height < 2:
        raise ValueError("No robust rejection is possible with these errors.")
    partners = [tuple(i for i,row in enumerate(matrix) if row[j] == "1") for j in range(m)]
    profiles = {}
    for k in range(2, height+1):
        for a in product(range(k), repeat=n):
            if len(set(a)) != k:
                continue
            b = tuple(max(a[i] for i in p) for p in partners)
            mask = sum(1 << h for h,(i,j) in enumerate(zeros) if a[i] > b[j])
            if mask:
                profiles.setdefault(mask,(a,b))

    # Delete dominated rejection sets. Branch on the least supported wrong pair.
    maximal = []
    for mask in sorted(profiles, key=lambda t: (-t.bit_count(), t)):
        if not any(mask & ~other == 0 for other in maximal):
            maximal.append(mask)
    supports = [[mask for mask in maximal if mask >> h & 1] for h in range(len(zeros))]
    order = sorted(range(len(zeros)), key=lambda h:len(supports[h]))

    @lru_cache(None)
    def cover(rest):
        if cover.cache_info().misses > 250_000:
            raise ValueError("Search limit exceeded. No optimum certified.")
        if not rest:
            return ()
        h = next(i for i in order if rest >> i & 1)
        best = None
        for mask in supports[h]:
            if rest & ~mask == 0:
                return (mask,)
            candidate = (mask,) + cover(rest & ~mask)
            if best is None or len(candidate) < len(best):
                best = candidate
        return best

    optimum = cover((1 << len(zeros))-1)
    return _physical([profiles[v] for v in optimum], n, m, lo, hi, ticks)


def capacity(r,d):
    """Largest rank size in a product of d chains of r levels."""
    if type(r) is not int or type(d) is not int or r < 1 or d < 0:
        raise ValueError("Use a positive level count and nonnegative lane count.")
    poly = [1]
    for _ in range(d):
        new = [0]*(len(poly)+r-1)
        total = 0
        for i in range(len(new)):
            if i < len(poly):
                total += poly[i]
            if i >= r:
                total -= poly[i-r]
            new[i] = total
        poly = new
    return poly[len(poly)//2]


def matched(n, tooth_error=0, gap_error=0, ticks=None):
    """Construct a minimum-lane identity relation without general set cover."""
    if type(n) is not int or not 1 <= n <= 4096:
        raise ValueError("Choose between 1 and 4096 matched pairs.")
    lo, hi = thresholds(tooth_error,gap_error)
    r = levels(lo,hi,n,ticks)
    if n == 1:
        return _physical([],1,1,lo,hi,ticks)
    if r < 2:
        raise ValueError("No robust rejection is possible with these errors.")
    d = 2
    while capacity(r,d) < n:
        d += 1
    while r > 2 and capacity(r-1,d) >= n:
        r -= 1

    def words(left, total, prefix=()):
        if not left:
            yield prefix
            return
        for x in range(max(0,total-(left-1)*(r-1)), min(r-1,total)+1):
            yield from words(left-1,total-x,prefix+(x,))

    it = words(d, d*(r-1)//2)
    digits = [next(it) for _ in range(n)]
    # Normalize each column independently. Skipped levels are harmless.
    cols = list(zip(*digits))
    return _physical([(col,col) for col in cols],n,n,lo,hi,ticks)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("matrix", nargs="*", help="One binary string per left piece")
    p.add_argument("--matched", type=int, help="Create this many exclusively matched pairs instead")
    p.add_argument("--tooth-error", default="0")
    p.add_argument("--gap-error", default="0")
    p.add_argument("--ticks", type=int, help="Restrict lengths to integer steps in this nominal gap")
    args = p.parse_args()
    try:
        if args.matched is not None:
            if args.matrix:
                p.error("Use a table or --matched.")
            result = matched(args.matched, args.tooth_error, args.gap_error, args.ticks)
        else:
            result = compile_fit(args.matrix, args.tooth_error, args.gap_error, args.ticks)
    except (ValueError,ZeroDivisionError) as error:
        p.error(str(error))
    print(json.dumps(result,indent=2))
