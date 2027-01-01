"""Exact finite checks for the five grid coordinates of surface_mesh.md."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod
import unittest

A = Q(1, 10)


def layers(b, m, n):
    """Grid sizes per layer, with independent row and column capacities."""
    a = m*n
    if min(m, n) < 1 or not 0 <= b < a**5:
        raise ValueError("Need positive capacities and 0 <= b < (mn)^5")
    if b+1 == a**5:
        return [(a,)*5]
    if not b:
        return [(1,)*5]
    result = []
    for r in range(5):
        b, digit = divmod(b, a)
        if digit:
            result.append((a,)*r + (digit,) + (1,)*(4-r))
            result.append((2, 1, 1, 1, 1))
    return result


def grid(s):
    return tuple(A*k/(s+1) for k in range(1, s+1))


def accepted(v, s, m, n):
    # Both end cuts and the interiors of the differences of opposed intervals.
    d = A/(s+1)
    if v < d or v > d*s:
        return False
    for i, j in product(range(m), range(n)):
        moving = (-d/2-i*d, -i*d)
        fixed = (m*j*d, d/2+m*j*d)
        if fixed[0]-moving[1] < v < fixed[1]-moving[0]:
            return False
    return True


def station(q, omega, p):
    x, y, z = q
    a, b, c = omega
    i, j, k = p
    return x+b*k-c*j, y+c*i-a*k, z+a*j-b*i


def legal(x, u, sizes, m, n):
    y, z, v, w, t = u
    q, omega = (x, y, z), (t-z, z-w, v-y)
    one = station(q, omega, (0, 0, 0))
    two = station(q, omega, (1, 0, 0))
    three = station(q, omega, (0, 1, 0))
    windows = (one[0], one[0], two[0], two[0], three[0])
    values = (one[1], one[2], two[1], two[2], three[2])
    if not 0 <= one[0] <= 6*len(sizes) or not all(0 <= v <= A for v in values):
        return False
    for j, size in enumerate(sizes):
        for i, s in enumerate(size):
            if abs(windows[i]-6*j-3) < (3 if i < 4 else 1):
                if not accepted(values[i], s, m, n):
                    return False
    return True


def shoulder(s, right):
    """Collapse a rectangle, retaining the base and the s marked spokes."""
    start, end = (1, 0) if right else (0, 1)
    corners = [(1, start), *((1, v) for v in sorted(grid(s), reverse=right)), (1, end)]
    apex, other = (0, start), (0, end)
    chain = corners+[other]
    triangles = {frozenset((apex, i, j)) for i, j in zip(chain, chain[1:])}
    edges = {t-{v} for t in triangles for v in t}
    for i, j in zip(chain, chain[1:]):
        e = frozenset((i, j))
        cofaces = [t for t in triangles if t > e]
        if len(cofaces) != 1:
            raise AssertionError("Expected a free edge")
        triangles.remove(cofaces[0])
        edges.remove(e)
    for v in (corners[0], corners[-1]):
        cofaces = [e for e in edges if v in e]
        if len(cofaces) != 1:
            raise AssertionError("Expected a free corner")
        edges.remove(cofaces[0])
    return edges == {frozenset((apex, v)) for v in [other]+corners[1:-1]}


def passage_graph(sizes):
    """Use the actual six-dimensional points, with one center per interface."""
    adj = defaultdict(set)
    centers = [(6*j,)+(A/2,)*5 for j in range(len(sizes)+1)]
    seen = set()
    for j, size in enumerate(sizes):
        h = 6*j+3
        for u in product(*(grid(s) for s in size[:4])):
            left, right = (h-3, *u, 0), (h+3, *u, A)
            if left in seen or right in seen:
                raise AssertionError("Socket collision")
            seen.update((left, right))
            for t in grid(size[4]):
                c = h+u[2]-u[0]
                path = (centers[j], left, (c-1, *u, t), (c+1, *u, t), right, centers[j+1])
                for a, b in zip(path, path[1:]):
                    adj[a].add(b)
                    adj[b].add(a)
    return adj


class Mesh(unittest.TestCase):
    def test_budget(self):
        for m, n in ((1, 1), (2, 1), (1, 3), (2, 3), (7, 5), (10**5, 10**3)):
            limit = (m*n)**5
            for b in [*range(min(500, limit)), limit-1, limit//2]:
                sizes = layers(b, m, n)
                self.assertLessEqual(len(sizes), 10)
                self.assertEqual(sum(prod(s)-1 for s in sizes), b)
                self.assertTrue(all(1 <= min(s) <= max(s) <= m*n for s in sizes))
            with self.assertRaises(ValueError):
                layers(limit, m, n)

    def test_gaps(self):
        for m, n in ((1, 1), (1, 4), (6, 1), (2, 3), (3, 4)):
            for s in range(1, 1+m*n):
                d = A/(s+1)
                for k in range(-1, 2*m*n+4):
                    v = k*d/2
                    self.assertEqual(accepted(v, s, m, n), v in grid(s))

    def test_shoulder(self):
        for s in (1, 2, 3, 4, 17, 33):
            for right in (False, True):
                self.assertTrue(shoulder(s, right))

    def test_geometry(self):
        for b, m, n in ((0, 1, 1), (19, 1, 2), (31, 2, 1), (242, 1, 3),
                        (273, 2, 2), (1023, 2, 2)):
            sizes = layers(b, m, n)
            adj = passage_graph(sizes)
            todo, seen = [next(iter(adj))], set()
            while todo:
                p = todo.pop()
                if p in seen:
                    continue
                seen.add(p)
                self.assertTrue(legal(p[0], p[1:], sizes, m, n))
                for q in adj[p]:
                    if q not in seen:
                        todo.append(q)
                        r = tuple((Q(i)+j)/2 for i, j in zip(p, q))
                        self.assertTrue(legal(r[0], r[1:], sizes, m, n))
            self.assertEqual(seen, set(adj))
            self.assertEqual(sum(map(len, adj.values()))//2-len(adj)+1, b)

    def test_wrong_stops(self):
        sizes = [(2, 2, 2, 2, 2)]*2
        for u in product(grid(2), repeat=4):
            c = 3+u[2]-u[0]
            for x in (c-1, c+1):
                self.assertTrue(legal(x, u+(0,), sizes, 2, 1))
                self.assertFalse(legal((x+c)/2, u+(0,), sizes, 2, 1))
            for i in range(4):
                p = (*u[:i], 0, *u[i+1:], 0)
                self.assertFalse(legal(Q(11, 2), p, sizes, 2, 1))
                self.assertTrue(legal(6, p, sizes, 2, 1))


if __name__ == "__main__":
    unittest.main()
