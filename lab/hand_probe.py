"""Notched Quilt. Row and column sweeps on paper squares.

python -B lab/hand_probe.py --check
python -B lab/hand_probe.py --size 4 --pairs 12 13 14
python -B lab/hand_probe.py --free 101 011 110

Internal indices are zero-based. A move is a nonempty line mask, positive
for rows, negative for columns. Output labels start at 1.
"""
import argparse
from collections import deque
from functools import lru_cache
from itertools import pairwise
from math import prod
from typing import NamedTuple


class Solution(NamedTuple):
    moves: tuple
    count: int | None


def diagonal(n):
    return tuple(1 << i for i in range(n))


def line(n):
    return tuple((i, i+1) for i in range(n-1))


def mask(indices):
    return sum(1 << j for j in indices)


def labels(m):
    return tuple(i for i in range(m.bit_length()) if m >> i & 1)


def display(moves):
    return " ".join(("R" if m > 0 else "C") +
                    "".join(str(j+1) for j in labels(abs(m))) for m in moves)


def menu(n, edges):
    if n < 1:
        raise ValueError("use a positive board size")
    if edges is None:
        return tuple(range(1, 1 << n))
    masks = set(diagonal(n))
    for i, j in edges:
        if i == j or not 0 <= min(i, j) <= max(i, j) < n:
            raise ValueError("choose pairs of distinct lines on the board")
        masks.add(mask((i, j)))
    return tuple(sorted(masks))


def cover(n, edges):
    """Split an optimal linear ordering at its fewest missing adjacencies."""
    allowed = set(menu(n, edges))

    def cut(i, j):
        return i >= 0 and mask((i, j)) not in allowed

    @lru_cache(None)
    def best(prior, remaining):
        if not remaining:
            return 0, 1, -1
        cost, count, first = n+1, 0, None
        for v in labels(remaining):
            price, ways, _ = best(v, remaining ^ (1 << v))
            price += cut(prior, v)
            if price < cost:
                cost, count, first = price, ways, v
            elif price == cost:
                count += ways
        return cost, count, first

    prior, remaining = -1, (1 << n)-1
    breaks, ways, _ = best(prior, remaining)
    paths = [[]]
    while remaining:
        _, _, x = best(prior, remaining)
        if cut(prior, x):
            paths.append([])
        paths[-1].append(x)
        prior, remaining = x, remaining ^ (1 << x)
    best.cache_clear()
    return tuple(map(tuple, paths)), 0 if breaks else ways//(2 if n > 1 else 1)


def sew(path):
    """Alternating moves from the even-out, odd-back order of path vertices."""
    n = len(path)
    if not n or min(path) < 0 or len(set(path)) < n:
        raise ValueError("need a nonempty simple path")
    vertices = tuple(range(n+1))
    cycle = vertices[::2]+vertices[1::2][::-1]+(0,)
    answer = []
    for a, b in pairwise(cycle):
        answer.append(mask(path[min(a, b):max(a, b)]))
        answer.append(-mask(path[max(0, b-1):b+1]))
    return tuple(answer)


def solve(n, edges):
    paths, hamilton = cover(n, edges)
    word = tuple(m for path in paths for m in sew(path))
    count = 2 if n == 1 else 4*(n+1)*hamilton if hamilton else None
    return Solution(word, count)


def validate(rows):
    n = len(rows)
    if not n or any(not 0 <= v < 1 << n for v in rows):
        raise ValueError("expected a nonempty square target")
    return n


def free_solution(rows):
    """Use a row echelon basis to realize a target with arbitrary parallel lines."""
    validate(rows)
    left, right, pivots = [], [], {}
    for i, row in enumerate(rows):
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j] = len(right)
                right.append(row)
                left.append(0)
            h = pivots[j]
            left[h] |= 1 << i
            row ^= right[h]
    if not left:
        return Solution((), 1)
    moves, prior, total = [], 0, 0
    for x, y in zip(left, right):
        moves.extend((prior ^ x, -y))
        prior, total = x, total ^ y
    moves.extend((prior, -total))
    r = len(left)
    return Solution(tuple(moves), 2*prod(2**r-2**i for i in range(r)))


# The independent physical model uses notch coordinates, no matrix arithmetic.
POSES = ((-1, 2), (1, -2), (1, 2), (-1, -2), (2, -1), (-2, 1), (2, 1), (-2, -1))
ROW = bytes(POSES.index((x, -y)) for x, y in POSES)
COLUMN = bytes(POSES.index((y, x)) for x, y in POSES)


def switches(n, edges):
    result = {}
    for m in menu(n, edges):
        result[m] = (ROW, tuple(i*n+j for i in labels(m) for j in range(n)))
        result[-m] = (COLUMN, tuple(i*n+j for j in labels(m) for i in range(n)))
    return result


def turn(state, operation):
    table, positions = operation
    new = bytearray(state)
    for i in positions:
        new[i] = table[new[i]]
    return bytes(new)


def goal(rows):
    n = validate(rows)
    return bytes((r >> j) & 1 for r in rows for j in range(n))


def replay(rows, edges, moves):
    n = validate(rows)
    ops = switches(n, edges)
    state = bytes(n*n)
    for m in moves:
        if m not in ops:
            raise ValueError("illegal sweep")
        state = turn(state, ops[m])
    return state == goal(rows)


def census(n, edges):
    """All shortest paths by direct notch BFS. Only for small boards."""
    if not 1 <= n <= 3:
        raise ValueError("use direct search only through size three")
    ops = tuple(switches(n, edges).values())
    start = bytes(n*n)
    q, seen = deque([start]), {start: (0, 1)}
    while q:
        v = q.popleft()
        depth, count = seen[v]
        for op in ops:
            w = turn(v, op)
            if w not in seen:
                seen[w] = depth+1, count
                q.append(w)
            elif seen[w][0] == depth+1:
                seen[w] = depth+1, seen[w][1]+count
    return {state: score for state, score in seen.items() if max(state) <= 1}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=3)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--pairs", nargs="*", help="two labels per pair, e.g. 12 23")
    group.add_argument("--free", nargs="+", help="binary target rows, allow all sets")
    parser.add_argument("--check", action="store_true", help="independent search up to 3")
    args = parser.parse_args()
    n = len(args.free) if args.free else args.size
    if not 1 <= n <= 9 or args.check and n > 3:
        parser.error("choose sizes 1 to 9, or only 1 to 3 with --check")
    if args.free:
        if any(len(row) != n or set(row)-set("01") for row in args.free):
            parser.error("use square binary rows")
        rows = tuple(int(row[::-1], 2) for row in args.free)
        edges, solution = None, free_solution(rows)
    else:
        rows, edges = diagonal(n), line(n)
        if args.pairs is not None:
            if any(len(x) != 2 or not x.isdecimal() for x in args.pairs):
                parser.error("use exactly two digits per pair")
            edges = tuple((int(a)-1, int(b)-1) for a, b in args.pairs)
        try:
            solution = solve(n, edges)
        except ValueError as exc:
            parser.error(str(exc))
    assert replay(rows, edges, solution.moves)
    print("Minimum sweeps", len(solution.moves))
    if solution.count is not None:
        print("Shortest scripts", solution.count)
    print(display(solution.moves))
    if args.check:
        length, ways = census(n, edges)[goal(rows)]
        assert length == len(solution.moves) and solution.count in (ways, None)
        print("Direct search", length, ways)


if __name__ == "__main__":
    main()
