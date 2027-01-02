"""Build and check the axis-aligned board in research/universal/universal_compile.md.

Vertices 0,...,n-1 are given in topological order. Edges are triples
(source, target, (price_x, price_y, price_z)). Indices in the input
remain the edge names, including when parallel edges have equal prices.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, pairwise
import unittest


@dataclass
class Board:
    width: F
    height: int
    boxes: dict
    costs: tuple
    rows: dict
    centers: tuple


def make_board(n, edges, bound, *, tune=(0, 0, 0)):
    """Optional probe half-extents compensate the cost of translating a solid."""
    if n < 2 or type(bound) is not int or bound < 0:
        raise ValueError('Expected two or more vertices and a nonnegative bound')
    if any(not 0 <= u < v < n or len(w) != 3
           or any(type(t) is not int or t < 0 for t in w) for u, v, w in edges):
        raise ValueError('Use a topological numbering and three nonnegative integer prices')
    a = F(1, 100*(n+len(edges)+1))
    if len(tune) != 3 or any(not isinstance(r, (int, F)) or not 0 <= r < a/2 for r in tune):
        raise ValueError('Use three rational half-extents strictly below half the width')
    rx, ry, rz = tune
    k = 16*(bound+1)
    b = [2+4*i*a for i in range(n)]
    cols = [(x-a, x) for x in b]
    rows = {}
    for j, e in enumerate(sorted(range(len(edges)), key=lambda i: edges[i][1])):
        u, v, w = edges[e]
        dx, dy, dz = (c+k*(v-u)-adjust for c, adjust in zip(w, (4*rx, 4*ry, 8*rz)))
        peak, valley = 4+4*j*a, 1+8*j*a
        second = dx + (b[v]-a/2 if v == n-1 else b[v]) + valley-peak
        i = len(cols)
        cols.extend([(peak, peak+a), (valley-a, valley), (second, second+a)])
        high, low, last = 4+4*j*a, 1+8*j*a, 2+4*j*a
        other = dy+low+last-high
        bands = [(high, high+a), (low-a, low), (other, other+a), (last-a, last)]
        for r, (p, q) in enumerate(pairwise((u, i, i+1, i+2, v))):
            rows[e, r] = p, q, bands[r], F(dz, 4)
    ymax = max([5]+[r[2][1]+a for r in rows.values()])
    boxes = {('station', i): (c, (-a, ymax), (-a, 0)) for i, c in enumerate(cols)}
    for name, (p, q, band, z) in rows.items():
        span = min(cols[p][0], cols[q][0]), max(cols[p][1], cols[q][1])
        boxes['row', name] = span, band, (z, z+a)
        for vertex in (p, q):
            boxes['shaft', name, vertex] = cols[vertex], band, (0, z)
    for u, y in ((0, 0), (n-1, 3)):
        boxes['tip', u] = cols[u], (y-a/2, y+a/2), (0, k+a)
    centers = ((b[0]-a/2, 0, k), (b[-1]-a/2, 3, k))
    c = 2*k*(n-1)
    offset = (c+b[-1]-b[0]-2*rx, c+3, c+2*k+2*rz)
    return Board(a, k, boxes, offset, rows, centers)


def measure(board, path, centered=False):
    """Minimize each coordinate by interval projection or replay central lines."""
    a = board.width
    total = [0, 0, 2*board.height+(a if centered else 0)]
    current = list(board.centers[0][:2])

    def visit(box):
        for j, (lo, hi) in enumerate(box[:2]):
            nxt = F(lo+hi, 2) if centered else max(lo, min(hi, current[j]))
            total[j] += abs(nxt-current[j])
            current[j] = nxt

    for e in path:
        for r in range(4):
            p, q, _, z = board.rows[e, r]
            for v in (p, q):
                visit(board.boxes['shaft', (e, r), v])
                total[2] += z+(a if centered else 0)
    visit(tuple((v, v) for v in board.centers[1][:2]))
    return tuple(total)


class UniversalCompile(unittest.TestCase):
    def check_board(self, n, edges):
        board = make_board(n, edges, 10)
        self.assertEqual(len(board.boxes), n+15*len(edges)+2)
        contacts = set()
        for k, box in board.boxes.items():
            self.assertTrue(all(hi-lo >= board.width for lo, hi in box))
            if k[0] == 'shaft':
                for u in (('station', k[2]), ('row', k[1])):
                    contacts.add(frozenset((u, k)))
            elif k[0] == 'tip':
                contacts.add(frozenset((('station', k[1]), k)))
        for i, j in combinations(board.boxes, 2):
            spans = [min(b, d)-max(a, c) for (a, b), (c, d)
                     in zip(board.boxes[i], board.boxes[j])]
            if frozenset((i, j)) in contacts:
                self.assertEqual(spans, [board.width, board.width, 0])
            else:
                self.assertLess(min(spans), 0, (i, j))

        def routes(v, path):
            if v == n-1:
                yield path
            for e, (u, w, _) in enumerate(edges):
                if v == u:
                    yield from routes(w, path+(e,))

        count = 0
        for path in routes(0, ()):
            charge = tuple(c+2*sum(edges[e][2][j] for e in path)
                           for j, c in enumerate(board.costs))
            self.assertEqual(measure(board, path), charge)
            centered = measure(board, path, True)
            self.assertTrue(all(c >= b for c, b in zip(centered, charge)))
            self.assertLess(sum(centered)-sum(charge), 1)
            count += 1
        return count

    def test_collision_and_price(self):
        self.assertEqual(self.check_board(2, []), 0)
        self.assertEqual(self.check_board(2, [(0, 1, (0, 0, 0))]*8), 8)
        edges = [(i, j, (j % 3, i % 3, (i+j) % 4))
                 for i in range(6) for j in range(i+1, 7)]
        self.assertEqual(self.check_board(7, edges[::-1]), 32)

    def test_three_choices(self):
        a = [(0, 1, (2, 0, 1)), (0, 1, (0, 2, 1)), (1, 2, (1, 1, 1)),
             (0, 2, (2, 2, 0))]
        self.assertEqual(self.check_board(3, a), 3)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            make_board(3, [(1, 0, (0, 0, 0))], 5)
        with self.assertRaises(ValueError):
            make_board(2, [(0, 1, (-1, 0, 0))], 5)


if __name__ == '__main__':
    unittest.main()
