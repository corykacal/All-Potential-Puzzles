"""Two Clips. Synthesize programs that rearrange jewels and close every lid.

A target lists the initial jewel wanted in each box, numbered from one.
"""

import argparse
from math import factorial, prod


def cycles(goal):
    if sorted(goal) != list(range(1, len(goal) + 1)):
        raise ValueError("list every box number once")
    seen = set()
    result = []
    for x in range(1, len(goal) + 1):
        if x not in seen:
            seq = []
            while x not in seen:
                seen.add(x)
                seq.append(x)
                x = goal[x - 1]
            result.append(tuple(seq))
    return result


def replay(n, program, clips):
    """Return palm then box contents, and all open boxes, after each exchange."""
    jewels = list(range(n + 1))
    opened = set()
    trace = [(tuple(jewels), ())]
    for x in program:
        if not 1 <= x <= n:
            raise ValueError("unknown box")
        opened.symmetric_difference_update((x,))
        if len(opened) > clips:
            raise ValueError("no free clip")
        jewels[x], jewels[0] = jewels[0], jewels[x]
        trace.append((tuple(jewels), tuple(sorted(opened))))
    return trace


def shortest_count(goal):
    """Count all unit-cost shortest programs with two clips."""
    lengths = [len(c) for c in cycles(goal) if len(c) > 1]
    even = [p for p in lengths if p % 2 == 0]
    if len(even) % 2:
        return 0
    r = len(even) // 2
    coeff = [1] + [0] * r
    for size in even:
        for j in range(r, 0, -1):
            coeff[j] += size * coeff[j - 1]
    return factorial(len(lengths) - r) * prod(lengths) * factorial(r) * coeff[r]


def _walk(path):
    """Open the next box before closing the last."""
    out = [path[0]]
    for x, y in zip(path, path[1:]):
        out.extend((y, x))
    out.append(path[-1])
    return out


def _bundle(anchor, guests):
    a = anchor[0]
    path = [a]
    for guest in guests:
        path.extend(guest)
        path.append(a)
    path.extend(anchor[1:])
    return _walk(path)


def _two(even, odd, fixed, cost):
    if not even:
        return [v for c in odd for v in _walk(c)]

    def pivot(c):
        j = min(range(len(c)), key=lambda i: (cost[c[i]], c[i]))
        return c[j:] + c[:j]

    def key(c):
        return cost[c[0]], c[0]

    even = sorted(map(pivot, even), key=key)
    odd = list(map(pivot, odd))
    # One central bundle. Every other bundle is a pair of even cycles.
    options = [(even[0], 0, even[1:])]
    if odd:
        options.append((min(odd, key=key), 1, even))
    if fixed:
        options.append((min(fixed, key=key), 2, even))
    best = None
    for base, offset, pool in options:
        small = 0
        for j in range(len(even) // 2):
            # Price of the extra openings. Each costs one more closure too.
            score = small + (len(even) - 2*j - 1 + offset) * cost[base[0]]
            if best is None or score < best[0]:
                best = score, base, pool, j
            small += cost[pool[j][0]]
    _, base, pool, j = best
    out = _bundle(base, pool[j:len(pool)-j])
    for i in range(j):
        out.extend(_bundle(pool[i], (pool[-1-i],)))
    for c in odd:
        if c != base:
            out.extend(_walk(c))
    return out


def _grow(seq):
    # Each new pair goes immediately before the first label of its cycle.
    return [x for i in range(len(seq)-2, 1, -2) for x in seq[i:i+2] * 2]


def _three(even, odd):
    out = [v for c in odd for v in _walk(c)]
    for u, v in zip(even[::2], even[1::2]):
        a, c = u[:2]
        b, d = v[:2]
        out.extend([a] + _grow(u) + [b, c, a, d, b, c] + _grow(v) + [d])
    return out


def solve(goal, clips=2, prices=None):
    """Return (minimum cost, program) or None if impossible."""
    parts = cycles(goal)
    cost = [0] + ([1] * len(goal) if prices is None else list(prices))
    if len(cost) != len(goal) + 1 or any(type(x) is not int or x <= 0 for x in cost[1:]):
        raise ValueError("give a positive integer price for each box")
    if type(clips) is not int or clips < 0:
        raise ValueError("invalid clip count")
    even = [c for c in parts if len(c) % 2 == 0]
    odd = [c for c in parts if len(c) > 1 and len(c) % 2]
    fixed = [c for c in parts if len(c) == 1]
    if len(even) % 2 or (clips < 2 and (even or odd)):
        return None
    word = _two(even, odd, fixed, cost) if clips == 2 else _three(even, odd)
    return sum(cost[x] for x in word), tuple(word)


def table(rows, clips=2, *, compact=False):
    """Rows give destinations. Use a second copy, or a sign pair if needed."""
    if clips < 2:
        raise ValueError("the table needs at least two clips")
    rows = [tuple(row) for row in rows]
    if not rows:
        return []
    degree = len(rows[0])
    if any(len(row) != degree for row in rows):
        raise ValueError("table rows must have the same size")
    signs = [(degree - len(cycles(row))) % 2 for row in rows]
    extra = (degree + 1, degree + 2) if any(signs) else ()
    programs = []
    for row, negative in zip(rows, signs):
        suffix = extra[::-1] if negative else extra
        output = row + (suffix if compact else tuple(x + degree for x in row))
        # solve() takes desired contents, the inverse of the physical action.
        programs.append(solve(output, clips)[1][::-1])
    return programs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("goal", type=int, nargs="*", default=[2, 1, 4, 3])
    parser.add_argument("--clips", type=int, default=2)
    parser.add_argument("--prices", type=int, nargs="+")
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    try:
        result = solve(args.goal, args.clips, args.prices)
    except ValueError as exc:
        parser.error(str(exc))
    if result is None:
        print("Impossible")
    else:
        price, script = result
        print("Minimum cost", price)
        print("Visits", len(script), "  Program", *script)
        if args.clips == 2 and args.prices is None:
            print("Shortest programs", shortest_count(args.goal))
        states = replay(len(args.goal), script, args.clips)
        if args.trace:
            for i, (jewels, opened) in enumerate(states):
                print(i, "Palm", jewels[0], "Boxes", *jewels[1:], "Open", *opened)
        if states[-1] != ((0, *args.goal), ()):
            raise AssertionError("program failed replay")
