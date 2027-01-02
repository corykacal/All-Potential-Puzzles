"""Checks for two_dials.py."""
from itertools import product
from math import pi, sqrt
import random
import unittest

if __package__:
    from . import two_dials as td
else:
    import two_dials as td

try:
    import pysat  # noqa: F401
    HAVE_SAT = True
except ImportError:
    HAVE_SAT = False


class Tables(unittest.TestCase):
    def test_tables(self):
        for title, t, u, v, single in td.TABLES:
            with self.subTest(title):
                self.assertTrue(td.plays_rooms(t, u, v))
                self.assertEqual(td.one_place(t, u, v), single)

    def test_same_tables_in_lean(self):
        """The three tables in proofs/TwoDials.lean are these."""
        from pathlib import Path
        for root in Path(__file__).resolve().parents:
            lean = root / "proofs" / "TwoDials.lean"
            if lean.exists():
                text = lean.read_text(encoding="utf-8")
                for t in (td.SEVEN, td.FOUR_SLIDERS, td.SIX_WINDOW):
                    for row in t:
                        self.assertIn("[" + ", ".join(map(str, row)) + "]", text)
                return
        self.skipTest("proofs/TwoDials.lean not found")

    def test_dials_are_needed(self):
        """The seven-room table fails as soon as one dial loses its last step."""
        self.assertFalse(td.plays_rooms(td.SEVEN, True, False))
        self.assertFalse(td.plays_rooms(td.SEVEN, False, True))

    def test_few_touching_pairs(self):
        """Random tables obey the count: at most 3v - 6 pairs without a wrap in both directions
        and at least three regions, and at most 3v pairs on two dials."""
        rng = random.Random(1)
        for _ in range(3000):
            a, b, k = rng.randint(1, 6), rng.randint(1, 6), rng.randint(1, 8)
            t = [[rng.choice([None, *range(k)]) if rng.random() < .3 else rng.randrange(k)
                  for _ in range(b)] for _ in range(a)]
            for u, v in product((False, True), repeat=2):
                regions, pairs = td.touching(t, u, v)
                if u and v:
                    self.assertLessEqual(pairs, 3 * regions)
                elif regions >= 3:
                    self.assertLessEqual(pairs, 3 * regions - 6)


class Solids(unittest.TestCase):
    def test_patch(self):
        rng = random.Random(2)
        for w in (.12, .05, .01, .002):
            self.assertTrue(td.patch_bounds_hold(w, 4000, rng))

    def test_patch_sharp_side(self):
        """Fingers pointing at each other touch, fingers turned away by the stated bound do not."""
        for w in (.1, .01, .001):
            self.assertTrue(td.fingers_meet(0, 0, w))
            for s, t in product((-1, 0, 1), repeat=2):
                if s or t:
                    self.assertFalse(td.fingers_meet(s * 1.01 * pi * sqrt(w), t * 1.01 * pi * sqrt(w), w))

    def test_three_pegs_read_pairs(self):
        """With a large plate the error is far below one cell, and it falls like one over the size."""
        rng = random.Random(3)
        shape = ((1., 0.), (-.4, .9), (-.6, -.8))
        for size in (1e3, 1e4, 1e5):
            corners = [(size * x, size * y) for x, y in shape]
            for _ in range(200):
                steps = [rng.uniform(-8, 8) for _ in range(3)]
                self.assertLess(td.plate_error(corners, [s / size for s in steps]), 1200 / size)

    def test_ball(self):
        """Small rotations of a ball: the error is quadratic in the size of the mazes."""
        rng = random.Random(4)
        dirs = ((1., 0., 0.), (0., 1., 0.), (.6, 0., .8))
        for s in (1e-1, 1e-2, 1e-3):
            for _ in range(200):
                t = [rng.uniform(-s, s) for _ in range(3)]
                self.assertLess(td.ball_error(dirs, t), 9 * s * s)


@unittest.skipUnless(HAVE_SAT, "python-sat is not installed")
class Search(unittest.TestCase):
    def test_small(self):
        self.assertEqual([x[:3] for x in td.smallest(4, False, False, 9)], [(9, 3, 3)])
        self.assertEqual([x[:3] for x in td.smallest(4, True, False, 6)], [(6, 3, 2)])
        self.assertEqual([x[:3] for x in td.smallest(5, True, True, 9)], [(9, 3, 3)])

    def test_found_tables_are_right(self):
        t = td.find_rooms(6, 4, 4, True, True)
        self.assertTrue(td.plays_rooms(t, True, True) and td.one_place(t, True, True))
        self.assertIsNone(td.find_rooms(6, 3, 5, True, True))
        self.assertIsNone(td.find_rooms(7, 3, 5, True, True))
        t = td.find_window(5, 4, 6, False, False, 4)
        self.assertTrue(td.plays_rooms(t, False, False))

    def test_five_rooms_need_a_window(self):
        for a, b in ((3, 3), (3, 4), (4, 4)):
            self.assertIsNone(td.find_rooms(5, a, b, False, False))


if __name__ == "__main__":
    unittest.main()
