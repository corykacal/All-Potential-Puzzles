"""Two optimal Night Line scripts with an exponentially wide edit.

See research/travel/night_frame.md. Print the shorter difference alone by running
python -B lab/test_night_frame.py 9
"""

from collections import Counter, deque
from itertools import product
from pathlib import Path
import sys
import unittest

if __package__:
    from .test_night_count import Transfers, components, model
else:
    from test_night_count import Transfers, components, model


def permissions(n):
    """One more row, if present, may use a center only alone."""
    if n < 9:
        raise ValueError("at least nine rows")
    p = n-6
    groups = ({p, p+4, n}, {p+1, p+3, n}, {p+2, p+4}, {p-1, p+1})
    return lambda s: len(s) <= 1 or any(s <= group for group in groups)


def scripts(n):
    """Return the two full home scripts by the boundary transfer constructor."""
    _, _, pivots = model.optimize([1]*n, permissions(n))
    p = n-6
    return tuple(tuple(model.script(pivots[:-1] + [last]))
                 for last in ((p, p+4), (p+1, p+3)))


def mirrored(n, left, right):
    return left + (n+1, n+1) + tuple(-x for x in reversed(right))


def difference(a, b):
    """Smallest half-open interval containing all differences of distinct scripts."""
    if len(a) != len(b) or a == b:
        raise ValueError("distinct equal-length scripts required")
    first = next(i for i in range(len(a)) if a[i] != b[i])
    last = next(i for i in reversed(range(len(a))) if a[i] != b[i])
    return first, last+1


def literal_paths(wiring, n, allowed, endpoints=None):
    """Enumerate shortest routes using only the traced wiring, without transfers."""
    graph = model.restrict(wiring, allowed)
    start, goal = endpoints or ("L"*n, "L"*(n-1)+"R")
    dist, queue = {goal: 0}, deque([goal])
    while queue:
        v = queue.popleft()
        for u, _ in graph[v]:
            if u not in dist:
                dist[u] = dist[v]+1
                queue.append(u)
    stack = [(start, ())]
    while stack:
        v, path = stack.pop()
        if v == goal:
            yield path
        for u, i in graph[v]:
            if dist[u] == dist[v]-1:
                sign = 1 if "LCR".index(u[i]) > "LCR".index(v[i]) else -1
                stack.append((u, path+(sign*(i+1),)))


class NightFrame(unittest.TestCase):
    def test_literal(self):
        a, b = scripts(9)
        for n in (9, 10):
            wiring = model.literal(n)
            self.assertEqual(set(literal_paths(wiring, n, permissions(n))), set(scripts(n)))
            if n == 9:
                endpoints = ("LLLRCRRRL", "LLLRCRRRR")
                local = set(literal_paths(wiring, n, permissions(n), endpoints))
                self.assertEqual(local, {a[181:221], b[181:221]})
                note = Path(__file__).resolve().parents[1] / "research/travel/night_frame.md"
                strips = note.read_text(encoding="utf-8").split("~~~")[3].strip().split("\n\n")
                self.assertEqual(local, {tuple(map(int, strip.split())) for strip in strips})
            else:
                four = set(literal_paths(wiring, n, permissions(9)))
                self.assertEqual(four, {mirrored(9, x, y) for x, y in product((a, b), repeat=2)})

    def test_frame(self):
        for n in range(9, 16):
            p, unit = n-6, 2**(n-5)
            a, b = scripts(n)
            size, width = 23*unit+34, 2*unit+8
            self.assertEqual((len(a), len(b)), (size, size))
            i, j = difference(a, b)
            self.assertEqual((j-i, i+j), (width, size))
            self.assertEqual((abs(a[i]), abs(b[i])), (p+2, p+4))
            self.assertEqual(Counter(a)-Counter(b), Counter((p, -p, p+1, -p-1)))
            self.assertEqual(Counter(b)-Counter(a), Counter((p+3, -p-3, p+4, -p-4)))
            ab, ba = mirrored(n, a, b), mirrored(n, b, a)
            self.assertEqual(Counter(ab), Counter(ba))
            self.assertEqual(difference(ab, ba), (i, len(ab)-i))
            self.assertEqual(len(ab)-2*i, 25*unit+44)

    def test_counts(self):
        for n in (9, 10, 13, 20, 40, 60):
            p = n-6
            solver = Transfers([1]*(n+1), permissions(n))
            self.assertEqual(solver.best[n], {frozenset((p, p+4)), frozenset((p+1, p+3))})
            self.assertTrue(all(len(solver.best[i]) == 1 for i in range(1, n)))
            self.assertEqual((solver.count(n), solver.count(n+1)), (2, 4))
            self.assertEqual(solver.d[n], 23*2**(n-5)+34)
            for row, count in ((p, 1), (p+4, 1), (n, 2)):
                prices = [1]*n
                prices[row-1] = 2
                weighted = Transfers(prices, permissions(n))
                self.assertEqual(weighted.count(n), count)

    def test_two_washers(self):
        for n in range(1, 7):
            wiring = model.literal(n)
            for table in model.families(n):
                if any(len(s) > 2 for s in table):
                    continue
                paths = list(literal_paths(wiring, n, table.__contains__))
                self.assertEqual(components(paths, 2), [len(paths)])
                self.assertTrue(all(Counter(s) == Counter(paths[0]) for s in paths))


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1].isdigit():
        a, b = scripts(int(sys.argv[1]))
        i, j = difference(a, b)
        print(f"Replace clicks {i+1} through {j} of {len(a)}.")
        for word in (a, b):
            print(*(f"{x:+d}" for x in word[i:j]))
    else:
        unittest.main()
