"""Independent checks for research/universal/turning_stops.md. Run with python -B lab/test_turning_stops.py"""
import os
import random
import sys
import unittest
from fractions import Fraction as F
from math import acos, cos, factorial, pi

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import turning_stops as t  # noqa: E402


def lens_points(n, m):
    """One exact sample point for every moving piece of two shallow caps."""
    lens = tuple(t.Q3(c) for c in (F(7), F(1, 5), F(36, 5)))
    pts, v = [], lens
    for _ in range(n):
        pts.append(v)
        v = t.mat_vec(t.exact_turn(0, n), v)
    v = t.mat_vec(t.exact_turn(1, m), lens)
    for _ in range(m - 1):
        pts.append(v)
        v = t.mat_vec(t.exact_turn(1, m), v)
    return pts + [(F(1, 9), F(1, 7), F(5)), (F(5), F(1, 7), F(1, 9))]


class TurningStops(unittest.TestCase):
    def test_arrangements_exact(self):
        for n, m, d in ((2, 2, F(1, 3)), (2, 3, F(1, 3)), (3, 3, F(1, 4)),
                        (3, 3, F(21, 100)), (2, 4, F(2, 5)), (3, 4, F(2, 5))):
            self.assertEqual(t.flood_stops(n, m, (d, d), lens_points(n, m)),
                             n * m * factorial(n + m - 1) // 2)

    def test_threefold_critical_depth_exact(self):
        # h^2 = 1/5 is critical.  A little deeper an orbit keeps growing.
        rng = random.Random(3)
        above = below = 0
        for _ in range(40):
            p = (F(1) + F(rng.randint(-90, 90), 1009),
                 F(1732, 1000) + F(rng.randint(-90, 90), 1013),
                 F(1) + F(rng.randint(-90, 90), 1019))
            # Theorem 1 of the note: at most 3 * 3 rotations from a lens point
            above = max(above, len(t.orbit_exact(3, 3, (F(1, 5),) * 2, p, 5000)))
            got = t.orbit_exact(3, 3, (F(19, 100),) * 2, p, 400)
            below = max(below, 401 if got is None else len(got))
        self.assertLessEqual(above, 5)
        self.assertGreater(below, 60)

    def test_piece_count(self):
        for n in range(3, 9):
            h = t.critical_depth(n)
            for d in (h + 1e-3, (h + 2 ** -0.5) / 2):
                self.assertEqual(t.two_caps(pi / 2, d, d, n, n).pieces(),
                                 2 * n + 2)
            if n != 4:
                self.assertFalse(t.two_caps(pi / 2, h - 1e-2, h - 1e-2, n, n,
                                            200).finite)

    def test_exact_range(self):
        # the criterion against the closure, for axes at any angle
        rng, seen = random.Random(11), {True: 0, False: 0}
        while min(seen.values()) < 25 or sum(seen.values()) < 200:
            n, m = rng.randint(2, 7), rng.randint(2, 7)
            a = rng.uniform(0.3, 2.8)
            h1, h2 = rng.uniform(0.02, 0.98), rng.uniform(0.02, 0.98)
            if acos(h1) + acos(h2) < a + 1e-3 or \
                    not t.in_range(a, h1, h2, n, m):
                continue
            full = t.holds_centre(a, h1, h2, n, m)
            self.assertEqual(t.two_caps(a, h1, h2, n, m, 250).finite, not full)
            seen[full] += 1

    def test_one_narrow_side(self):
        rng, done = random.Random(4), 0
        while done < 60:
            n, m = rng.randint(2, 6), rng.randint(2, 9)
            a = rng.uniform(0.3, 2.8)
            h1, h2 = rng.uniform(0.02, 0.98), rng.uniform(0.02, 0.98)
            if acos(h1) + acos(h2) < a + 1e-3 or min(h1, h2) <= cos(a) or \
                    t.half_width(a, h1, h2) > pi / n:
                continue
            self.assertTrue(t.two_caps(a, h1, h2, n, m).finite)
            done += 1

    def test_finite_groups(self):
        for h in (0.7, 0.4, 0.1):
            self.assertTrue(t.two_caps(pi / 2, h, h, 4, 4).finite)
            self.assertTrue(t.two_caps(pi / 2, h, h, 2, 7).finite)

    def test_helicopter(self):
        axes = t.helicopter_axes()
        cosines = set()
        for g in range(12):
            for row in t.coincidences(axes, g).values():
                cosines |= {c for c, _ in row}
        self.assertEqual(cosines, {F(1), F(-1), F(1, 3), F(-1, 3)})
        self.assertEqual(t.partial_denominators(8),
                         [3 ** k for k in range(1, 9)])

    def test_helicopter_loop(self):
        path, values, g = t.helicopter_loop()
        self.assertEqual(path[-1], (4, -1, 0))
        self.assertEqual(values, [1, 5, 4, -1, 4, 5])
        self.assertEqual(g[0][0] + g[1][1] + g[2][2], F(-7, 9))
        # every partial turn carries the cut of a neighbour onto the cut
        # of the grip that is half-turned next
        for k, other in ((0, t.A), (3, t.B)):
            a, r = t.LOOP[k]
            source = [b for b in t.helicopter_axes() if other == tuple(
                sum(r[i][s] * b[s] for s in range(3)) for i in range(3))]
            self.assertEqual(len(source), 1)
            self.assertEqual(sum(x * y for x, y in zip(source[0], a)), 1)

    def test_common_puzzles_have_no_partial_stop(self):
        faces = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1),
                 (0, 0, -1)]
        corners = [(x, y, z) for x in (1, -1) for y in (1, -1)
                   for z in (1, -1)]
        for axes, allowed in ((faces, {F(1), F(0), F(-1)}),
                              (corners, {F(1), F(-1, 2)})):
            for g in range(len(axes)):
                for row in t.coincidences(axes, g).values():
                    self.assertTrue({c for c, _ in row} <= allowed)


if __name__ == "__main__":
    unittest.main()
