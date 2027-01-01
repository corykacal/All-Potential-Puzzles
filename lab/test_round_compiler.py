"""Exact checks of the translated-solid version of the three-meter maze."""
from fractions import Fraction as F
from itertools import combinations
import unittest

if __package__:
    from .test_universal_compile import make_board
else:
    from test_universal_compile import make_board


def interval_dp(start, intervals, finish):
    """Shortest travel over the whole grid of breakpoints, including fixed ends."""
    grid = sorted({start, finish}.union(*(set(pair) for pair in intervals)))
    dp = {start: 0}
    for a, b in intervals+[(finish, finish)]:
        dp = {x: min(cost+abs(x-y) for y, cost in dp.items())
              for x in grid if a <= x <= b}
    return dp[finish]


def meters(board, path, radii):
    """Read the shaft cores and levels from box geometry only."""
    rx, ry, rz = radii
    a, b = board.centers
    heights = a[2]+b[2]+2*rz
    openings = [[], []]
    for edge in path:
        for row in range(4):
            shafts = [box for name, box in board.boxes.items()
                      if name[:2] == ('shaft', (edge, row))]
            assert len(shafts) == 2
            for box in shafts:
                heights += box[2][1]-box[2][0]+2*rz
                for i, r in enumerate((rx, ry)):
                    lo, hi = box[i]
                    openings[i].append((lo+r, hi-r))
    return tuple(interval_dp(a[i], openings[i], b[i]) for i in range(2))+(heights,)


class SolidMaze(unittest.TestCase):
    def test_prices_and_clearance(self):
        n = 6
        edges = [(i, j, (i % 2, j % 3, (j-i) % 3))
                 for i in range(n-1) for j in range(i+1, n)][::-1]
        edges.append(edges[-1])
        raw = make_board(n, edges, 0)
        a = raw.width

        def paths(vertex=0):
            if vertex == n-1:
                yield ()
            for i, (v, w, _) in enumerate(edges):
                if vertex == v:
                    for tail in paths(w):
                        yield (i,)+tail

        routes = list(paths())
        self.assertEqual(len(routes), 24)
        for radii in [(a/3,)*3, (49*a/100, a/7, a/100)]:
            x, y, z = radii
            tuned = make_board(n, edges, 0, tune=radii)
            self.assertEqual(tuned.costs, (raw.costs[0]-2*x, raw.costs[1], raw.costs[2]+2*z))
            for left, right in combinations(tuned.boxes.values(), 2):
                gap = max(max(lo, u)-min(hi, v) for (lo, hi), (u, v) in zip(left, right))
                self.assertTrue(gap == 0 or gap >= a)
            for path in routes:
                j = len(path)
                charges = [2*sum(edges[e][2][axis] for e in path) for axis in range(3)]
                extra = ((8*j-2)*x, 8*j*y, (16*j+2)*z)
                self.assertLess(sum(extra), 1)
                self.assertEqual(meters(raw, path, radii),
                                 tuple(c+w+d for c, w, d in zip(raw.costs, charges, extra)))
                self.assertEqual(meters(tuned, path, radii),
                                 tuple(c+w for c, w in zip(tuned.costs, charges)))

    def test_tie_broken_and_repaired(self):
        edges = [(0, 1, (0, 0, 0)), (1, 2, (0, 0, 0)), (0, 2, (0, 0, 0))]
        raw = make_board(3, edges, 0)
        r = raw.width/3
        radii = (r,)*3
        direct, detour = (meters(raw, p, radii) for p in ((2,), (0, 1)))
        self.assertEqual(sum(detour)-sum(direct), 32*r)
        tuned = make_board(3, edges, 0, tune=radii)
        for p in ((2,), (0, 1)):
            self.assertEqual(meters(tuned, p, radii), tuned.costs)

    def test_disconnected_piece_collar(self):
        # An asymmetric pair can turn the corner where its bounding box cannot.
        board = make_board(2, [(0, 1, (0, 0, 0))], 0)
        shaft = board.boxes['shaft', (0, 0), 0]
        room = board.boxes['station', 0]
        r = board.width/3
        x = sum(shaft[0])/2
        y0 = shaft[1][0]

        def legal(points):
            return all(any(all(lo <= p <= hi for p, (lo, hi) in zip(point, box))
                           for box in board.boxes.values()) for point in points)

        for level in range(-2, 4):
            z = level*r/2
            for shift in range(-4, 9):
                y = y0+shift*r/2
                points = [(x, y-r, z-r), (x, y+r, z+r)]
                fits = room[1][0]+r <= y <= room[1][1]-r
                for _, py, pz in points:
                    if pz > 0:
                        fits &= y0 <= py <= shaft[1][1]
                self.assertEqual(legal(points), fits)
        self.assertTrue(legal([(x, y0-r, -r), (x, y0+r, r)]))
        self.assertFalse(legal([(x, y0-r, r)]))

    def test_invalid(self):
        for radii in ((0, 0, F(1, 600)), (-1, 0, 0), (0, 0), (0.0,)*3):
            with self.assertRaises(ValueError):
                make_board(2, [], 0, tune=radii)


if __name__ == '__main__':
    unittest.main()
