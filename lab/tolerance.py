"""Exact synthesis of small two-move puzzles under a bounded price error.

An input line contains one binary string per entrance. A '1' means the
corresponding (entrance ID, exit ID) must have exactly one affordable route.
See research/travel/price_tolerance.md for the physical and observation assumptions.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import json


def _pairs(matrix):
    if (not isinstance(matrix, (tuple, list)) or not matrix
            or not all(isinstance(row, str) and row and set(row) <= set("01") for row in matrix)
            or len({len(row) for row in matrix}) != 1):
        raise ValueError("Provide a rectangular list of binary strings.")
    pairs = [(i, j) for i, row in enumerate(matrix) for j, c in enumerate(row) if c == "1"]
    if not 1 <= len(pairs) <= 16:
        raise ValueError("Exact search supports 1 to 16 accepted pairs.")
    return pairs


def _partition(pairs, height):
    """Minimize copies, then maximum height, then physical row count."""
    full = (1 << len(pairs)) - 1

    @lru_cache(None)
    def shape(mask):
        # Reverse inclusion order gives the entrance potential ranks.
        by_row = {}
        while mask:
            bit = mask & -mask
            i, j = pairs[bit.bit_length() - 1]
            by_row[i] = by_row.get(i, 0) | (1 << j)
            mask ^= bit
        chain = sorted(set(by_row.values()), key=int.bit_count, reverse=True)
        if any(b & ~a for a, b in zip(chain, chain[1:])):
            return None
        return len(chain), len(by_row) + chain[0].bit_count()

    @lru_cache(None)
    def solve(mask, h):
        if not mask:
            return 0, 0, ()
        whole = shape(mask)
        if whole and whole[0] <= h:
            return 1, whole[1], (mask,)
        pivot = mask & -mask
        rest = mask ^ pivot
        best = None
        subset = rest
        while True:
            part = subset | pivot
            dims = shape(part)
            if dims and dims[0] <= h:
                count, rows, tail = solve(mask ^ part, h)
                candidate = (1 + count, dims[1] + rows, (part,) + tail)
                if best is None or candidate < best:
                    best = candidate
            if subset == 0:
                return best
            subset = (subset - 1) & rest

    # Optimize height globally. A locally smaller height can waste rows if
    # another disjoint part already forces the maximum.
    lo, hi = 1, min(height, len(pairs))
    copies = solve(full, hi)[0]
    while lo < hi:
        mid = (lo + hi) // 2
        if solve(full, mid)[0] == copies:
            hi = mid
        else:
            lo = mid + 1
    _, rows, parts = solve(full, lo)
    return lo, rows, [[pair for b, pair in enumerate(pairs) if mask >> b & 1] for mask in parts]


def _build(matrix, partition, gap):
    height, rows, blocks = partition
    copies = []
    low = (height * gap + 1) // 2
    for block in blocks:
        starts = [0] * len(matrix)
        ends = [0] * len(matrix[0])
        neighbors = {}
        for i, j in block:
            neighbors.setdefault(i, set()).add(j)
        degrees = sorted({len(n) for n in neighbors.values()}, reverse=True)
        for i, cols in neighbors.items():
            rank = degrees.index(len(cols))
            starts[i] = low + gap * rank
            for j in cols:
                price = 1 + gap * (height - 1 - rank)
                ends[j] = min(ends[j] or price, price)
        copies.append(dict(entrances=starts, exits=ends))
    good = low + (height - 1) * gap + 1
    # At height one no direct pair is forbidden locally. A return to S
    # costs at least 2*low extra, which can exceed the requested gap.
    bad = good + (2 * low if height == 1 else gap)
    return dict(copies=copies, height=height, rows=rows, max_good=good,
                min_bad=bad, cap=good, error_supremum=str(Fraction(1, 3 * height - 1)))


def compile_board(matrix, gap=1, height=None):
    """Give an exact nominal board, with the requested absolute price gap."""
    pairs = _pairs(matrix)
    if height is None:
        height = len(pairs)
    if type(height) is not int or height < 1 or type(gap) is not int or gap < 1:
        raise ValueError("Height and gap must be positive integers.")
    return _build(matrix, _partition(pairs, height), gap)


def robust_board(matrix, error):
    """Minimize copies with a fixed relative error bound, using integer prices."""
    pairs = _pairs(matrix)
    error = Fraction(error)
    p, q = error.numerator, error.denominator
    if p < 0 or 2 * p >= q:
        raise ValueError("The relative error must be nonnegative and strictly below 1/2.")
    allowed = max(h for h in range(1, len(pairs)+1) if p * (3*h-1) < q)
    layout = _partition(pairs, allowed)
    # Even gap 2m, G=(3R-2)m+1. Need m*(q-p*(3R-1))>p.
    m = p // (q - p * (3 * layout[0] - 1)) + 1
    out = _build(matrix, layout, 2*m)
    out["cap"] = (p + q) * out["max_good"]
    out["relative_error"] = str(error)
    for copy in out["copies"]:
        for prices in copy.values():
            for i in range(len(prices)):
                prices[i] *= q
    for name in ("max_good", "min_bad"):
        out[name] *= q
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", nargs="+", help="One 0/1 string per entrance")
    parser.add_argument("--error", help="Relative error, e.g. 1/8 or 0.12")
    parser.add_argument("--height", type=int, help="Maximum distinct nonempty neighborhoods per copy")
    parser.add_argument("--gap", type=int, help="Minimum absolute price gap")
    args = parser.parse_args()
    try:
        if args.error is not None:
            if args.height is not None or args.gap is not None:
                parser.error("Choose --error or nominal --height and --gap settings.")
            result = robust_board(args.matrix, args.error)
        else:
            result = compile_board(args.matrix, 1 if args.gap is None else args.gap, args.height)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
