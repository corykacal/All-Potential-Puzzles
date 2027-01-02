"""Straight bars in a box with a comb, as in proofs/TakeApart.lean.

rules[j] is a list of sets. Bar j can come out when all bars of one of these sets are out.
`python3 -B lab/bar_box.py` prints the cubes of a small example and its longest shortest solution.
"""
from collections import deque


def build(rules):
    """The cubes of the bars at home, and a test for the cubes of the box."""
    n = len(rules)
    lanes = max(1, max(len(r) for r in rules))
    length, play = 2 * lanes * n, 2 * lanes - 2
    right = length + play + 1
    bars = []
    for i in range(n):
        cubes = {(x, 0, i) for x in range(length + 1)} | {(2 * lanes * i, -1, i)}
        for j, sets in enumerate(rules):
            for r, need in enumerate(sets):
                if i != j and i in need:
                    cubes.add((2 * (lanes * j + r), 1, i))
        bars.append(cubes)
    shut = {2 * (lanes * j + r) for j in range(n) for r in range(len(rules[j]), lanes)}

    def wall(x, y, z):
        if not (-1 <= x <= right and -5 <= y <= 4 and -2 <= z <= n):
            return False
        return (x in (-1, right) or y in (-5, 4) or z == -2 or (z == n and y <= 0)
                or (y == 1 and z >= 0 and x % 2 == 1) or (y == 3 and x % 2 == 1)
                or (y == 1 and z == n and x in shut))

    return bars, wall


def leaves(bars, wall, out, j):
    """Search all slides of bar j while the other bars stay at home."""
    n = len(bars)
    taken = set().union(*(bars[i] for i in range(n) if i != j and i not in out))

    def room(a, b, c):
        return not any((x + a, y + b, z + c) in taken or wall(x + a, y + b, z + c)
                       for x, y, z in bars[j])

    assert room(0, 0, 0)
    seen, todo = {(0, 0, 0)}, deque([(0, 0, 0)])
    while todo:
        a, b, c = todo.popleft()
        if j + c > n:
            return True
        for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            e = (a + d[0], b + d[1], c + d[2])
            if e not in seen and room(*e):
                seen.add(e)
                todo.append(e)
    return False


def longest(rules):
    """The largest distance between two joined positions of the puzzle."""
    n = len(rules)
    free = [[any(set(s) <= {i for i in range(n) if m >> i & 1} for s in rules[j])
             for j in range(n)] for m in range(2 ** n)]
    best = 0
    for start in range(2 ** n):
        dist, todo = {start: 0}, deque([start])
        while todo:
            m = todo.popleft()
            best = max(best, dist[m])
            for j in range(n):
                k = m ^ (1 << j)
                if k not in dist and free[m & ~(1 << j)][j]:
                    dist[k] = dist[m] + 1
                    todo.append(k)
    return best


if __name__ == "__main__":
    example = [[set()], [{0}], [{0, 1}], [{0, 1, 2}]]
    bars, wall = build(example)
    for i, cubes in enumerate(bars):
        print("bar", i, "pin", [c[0] for c in cubes if c[1] == -1],
              "teeth", sorted(c[0] for c in cubes if c[1] == 1))
    print("longest shortest solution", longest(example))
