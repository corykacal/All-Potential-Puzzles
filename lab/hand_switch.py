"""Crown Key. Turn the pointer one notch (< >) or tip a whole pile (L R)."""

import argparse
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, gcd, prod


def _check(n, span, misses):
    if n < 3 or not 0 < 2 * span < n or misses < 0:
        raise ValueError("need n >= 3, 0 < span < n/2 and nonnegative misses")


def optimum(n, span, misses=0):
    """Return clicks, tips and number of shortest scripts, or None."""
    _check(n, span, misses)
    if gcd(n, span) != 1:
        return None
    h = misses + 1
    return span * (n - span), h * (n - 1), 2 ** (h + 1)


def solve(n, span, misses=0, mirror=False, first=None):
    """Construct one optimum from the two free choices in the theorem."""
    if optimum(n, span, misses) is None:
        return None
    h = misses + 1
    if first is not None and (len(first) != h or set(first) - set("LR")):
        raise ValueError("first must supply one L or R for each initial tip")
    # Extend a settled interval backwards in span order. Each tip goes inward.
    ends = {-1: 0, 1: 0}
    side = -1 if mirror else 1
    cursor = 0
    reverse = []
    for k in range(1, n):
        cross = (k * span) % n
        if min(cross, n - cross) < span:
            side = -side
        x = (ends[side] + side * span) % n
        ends[side] = x
        amount = (cursor - x) % n
        clicks = ">" * amount if amount < n - amount else "<" * (n - amount)
        tips = ("L" if side == 1 else "R") * h
        if k == n - 1 and first is not None:
            tips = first
        reverse.append(tips + clicks)
        cursor = x
    return cursor, "".join(reversed(reverse))


def replay(n, span, start, script, omitted=()):
    """Move actual pile heights. Omitted tips are numbered from one."""
    _check(n, span, 0)
    if not 0 <= start < n:
        raise ValueError("invalid pointer position")
    holes = set(omitted)
    pos, tip = start, 0
    piles = [1] * n
    for key in script:
        if key in "<>":
            pos = (pos + (1 if key == ">" else -1)) % n
        elif key in "LR":
            tip += 1
            if tip in holes:
                continue
            dest = (pos + (span if key == "R" else -span)) % n
            piles[dest] += piles[pos]
            piles[pos] = 0
        else:
            raise ValueError("use only < > L R")
    if any(i < 1 or i > tip for i in holes):
        raise ValueError("no such tip")
    return pos, tuple(piles)


def layered(n, moves, h):
    """Test the tight omission criterion on chronological (source, target) pairs."""
    if n < 2 or h < 1:
        raise ValueError("need n >= 2 and h >= 1")
    seen = [0] * n
    for x, y in moves:
        if not 0 < x < n or not 0 <= y < n or x == y:
            return False
        seen[x] += 1
        if y and seen[y] >= seen[x]:
            return False
    return seen[1:] == [h] * (n - 1)


def catalan_copies(heights, labeled=False):
    """The three-branch upper assignment for a height reading."""
    return prod((factorial(k) if labeled else 1) * (comb(2*k - 2, k - 1) // k)
                for k in heights if k)


def height_model(n, edges=None):
    """Small finite table for branch_slots.compile_kit with the pointer factored out."""
    if n < 2:
        raise ValueError("need at least two sites")
    readings = tuple(tuple(s.count(i) for i in range(n))
                     for s in combinations_with_replacement(range(n), n))
    index = {s: i for i, s in enumerate(readings)}
    rows = []
    for u, v in combinations(range(n), 2) if edges is None else edges:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError("invalid contact")
        for x, y in ((u, v), (v, u)):
            row = []
            for s in readings:
                a = list(s)
                a[y] += a[x]
                a[x] = 0
                row.append(index[tuple(a)])
            rows.append(tuple(row))
    return readings, tuple(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=8)
    parser.add_argument("span", type=int, nargs="?", default=3)
    parser.add_argument("--misses", type=int, default=0)
    parser.add_argument("--first", help="L/R choices for the opening set of tips")
    parser.add_argument("--mirror", action="store_true")
    args = parser.parse_args()
    try:
        score = optimum(args.n, args.span, args.misses)
        if score is None:
            print("Impossible. Transfers preserve separate residue classes.")
            return
        start, word = solve(args.n, args.span, args.misses, args.mirror, args.first)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"Start at {start}. Play {word}")
    print(f"{score[0]} clicks + {score[1]} tips = {len(word)} actions.")
    noun = "tip" if args.misses == 1 else "tips"
    print(f"{score[2]} shortest programs survive up to {args.misses} missed {noun}.")


if __name__ == "__main__":
    main()
