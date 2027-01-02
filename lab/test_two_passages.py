"""Exact examples for research/gates/planar_passages.md."""
from fractions import Fraction as Q
from itertools import combinations
import unittest

if __package__:
    from .convex_words import Gate
else:
    from convex_words import Gate


def section(vertices, axis, value):
    """Endpoints of a section by coordinate axis = value, in the other coordinate."""
    other = 1-axis
    hits = [p[other] for p in vertices if p[axis] == value]
    for a, b in combinations(vertices, 2):
        if min(a[axis], b[axis]) < value < max(a[axis], b[axis]):
            t = Q(value-a[axis], b[axis]-a[axis])
            hits.append(a[other]+t*(b[other]-a[other]))
    return (min(hits), max(hits)) if hits else ()


def insert(axis, value, t):
    return (value, t) if axis == 0 else (t, value)


def samples(polygons):
    """Input consists of two disjoint planar convex hulls with nonnegative vertices."""
    result = [set(poly) for poly in polygons]
    for i, poly in enumerate(polygons):
        for axis in (0, 1):
            for t in section(poly, axis, 0):
                result[i].add(insert(axis, 0, t))
    todo = [(i, p) for i in (0, 1) for p in result[i]]
    while todo:
        i, p = todo.pop()
        for axis in (0, 1):
            a, b = [section(poly, axis, p[axis]) for poly in polygons]
            if not a or not b:
                continue
            if a[1] < b[0]:
                pair = a[1], b[0]
            else:
                assert b[1] < a[0]
                pair = a[0], b[1]
            if p[1-axis] == pair[i]:
                q = insert(axis, p[axis], pair[1-i])
                if q not in result[1-i]:
                    result[1-i].add(q)
                    todo.append((1-i, q))
    return result


def price(points, first, r, rates):
    def dist(a, b):
        return sum(c*abs(u-v) for c, u, v in zip(rates, a, b))
    costs = {p: dist((0, 0), p) for p in points[first]}
    for i in range(1, r+1):
        costs = {q: min(v+dist(p, q) for p, v in costs.items())
                 for q in points[(first+i) % 2]}
    return 2*min(costs.values()) + 2*r+3


class TwoPassages(unittest.TestCase):
    def test_staircase(self):
        a, b = samples([[(0, 0), (6, 0), (0, 6)], [(1, 6), (6, 1), (6, 6)]])
        self.assertEqual(a, {(0, 0)} | {(i, 6-i) for i in range(7)})
        self.assertEqual(b, {(6, 6)} | {(i, 7-i) for i in range(1, 7)})

    def test_samples(self):
        for pair in (
            [[(1, 1), (7, 2), (1, 6)], [(2, 7), (7, 3), (7, 8)]],
            [[(0, 2), (5, 7)], [(2, 0), (6, 3), (6, 6)]],
            [[(0, 0), (2, 0), (2, 4), (0, 4)], [(5, 0), (6, 0), (4, 3)]],
        ):
            points = samples(pair)
            for rates in ((1, 3), (4, 1)):
                gate = Gate(pair, [rates], [1])
                for first in (0, 1):
                    for r in range(3):
                        word = (1+first, 2-first)*r + (1+first,)
                        self.assertEqual(gate.solve(word)['costs'][0],
                                         price(points, first, r, rates))

    def test_tetrahedra(self):
        a = [(3, 3, 2), (2, 3, 2), (2, Q(5, 2), 2), (3, 3, 1)]
        b = [(y, x, 5-z) for x, y, z in a]
        gate = Gate([a, b], [(1, 1, 1)], [1])
        for first in (0, 1):
            for r in range(3):
                word = (1+first, 2-first)*r + (1+first,)
                answer = gate.solve(word)
                expected = 4*r+19+2*first-Q(3, 2**r)
                self.assertEqual(answer['costs'], (expected,))
                pair = (3-Q(1, 2**r), 3-Q(1, 2**(r+1)))
                if (first+r) % 2:
                    pair = pair[::-1]
                self.assertEqual(answer['poses'][r][:2], pair)


if __name__ == '__main__':
    unittest.main()
