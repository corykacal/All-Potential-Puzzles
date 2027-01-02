# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""Full searches for lab/classic_rod_boxes.py. Run: python -B lab/test_classic_rod_boxes.py"""
from itertools import combinations
import unittest

from classic_rod_boxes import BOXES, crossed_bars, fits, half22, railway, rings, row, rush_hour, small_codes, wolf
import rod_box

# plates, helpers, rods, positions, shortest solution
TABLE = {
    "rings3": (5, 0, 5, 8, 5),
    "rings5": (9, 0, 14, 32, 21),
    "spin": (13, 0, 27, 128, 85),
    "hanoi3": (8, 0, 15, 27, 7),
    "hanoi4": (11, 0, 27, 81, 15),
    "slide22": (9, 3, 12, 24, 6),
    "slide23": (45, 30, 95, 720, 21),
    "rush": (10, 0, 11, 34, 10),
    "wolf": (6, 2, 6, 10, 7),
    "bars": (7, 0, 7, 22, 9),
    "rings3s": (4, 0, 4, 8, 5),
    "slide22s": (5, 0, 4, 12, 6),
    "railway": (5, 0, 4, 12, 6),
    "rushs": (7, 0, 9, 34, 10),
    "wolfs": (5, 0, 5, 10, 7),
    "barss": (6, 0, 7, 22, 9),
}

# As many illegal settings as the box has rods. No rule that the legal settings meet forbids two of them.
APART = {
    "rings3": [2, 4, 8, 15, 16],
    "rings5": [2, 4, 8, 15, 16, 32, 57, 62, 64, 128, 225, 230, 248, 256],
    "spin": [2, 4, 8, 15, 16, 32, 57, 62, 64, 128, 225, 230, 248, 256, 512, 897, 902, 920, 992, 1024,
             2048, 3585, 3590, 3608, 3680, 3968, 4096],
    "hanoi3": [4, 32, 45, 46, 52, 55, 58, 107, 113, 114, 168, 171, 178, 198, 208],
    "hanoi4": [36, 260, 288, 301, 302, 308, 311, 314, 363, 369, 370, 424, 427, 434, 454, 464, 851, 907,
               913, 914, 1352, 1355, 1362, 1418, 1574, 1584, 1668],
    "slide22": [67, 73, 79, 90, 99, 105, 139, 140, 153, 161, 259, 278],
    "rush": [8, 32, 65, 68, 128, 208, 268, 451, 512, 816, 962],
    "wolf": [0, 3, 6, 13, 16, 42],
    "bars": [2, 5, 8, 44, 48, 61, 80],
    "rings3s": [3, 4, 9, 10],
    "slide22s": [10, 22, 28, 31],
    "railway": [10, 22, 28, 31],
    "rushs": [16, 22, 26, 36, 56, 61, 109, 119, 122],
    "wolfs": [5, 9, 15, 19, 30],
    "barss": [11, 23, 28, 36, 56, 61, 63],
}


class ClassicRodBoxes(unittest.TestCase):
    def test_boxes_play_exactly_like_the_puzzles(self):
        self.assertEqual(set(TABLE), set(BOXES))
        for name, want in TABLE.items():
            with self.subTest(name):
                got = row(BOXES[name]())
                self.assertEqual((got[0], got[1], got[2], got[4], got[6]), want)

    def test_every_rod_is_needed(self):
        """The check fails as soon as one rod is left out."""
        for name in APART:
            for i in range(TABLE[name][2]):
                less = BOXES[name]()
                del less.coded[i]
                with self.subTest(name, rod=i), self.assertRaises((AssertionError, KeyError)):
                    less.check()

    def test_no_shorter_list_for_the_same_settings(self):
        for name, bad in APART.items():
            box = BOXES[name]()
            n, legal = len(box.plates), set(box.legal())
            self.assertEqual(len(set(bad)), len(box.rules))
            self.assertFalse(legal & set(bad))
            seen = {}
            for x, y in combinations(bad, 2):
                same = [i for i in range(n) if not (x ^ y) >> i & 1]
                # A rule that forbids both reads plates on which x and y agree, at most three of them.
                for c in combinations(same, min(3, len(same))):
                    m = sum(1 << i for i in c)
                    if m not in seen:
                        seen[m] = {s & m for s in legal}
                    self.assertIn(x & m, seen[m], (name, x, y))

    def test_fewest_plates_with_one_setting_for_each_position(self):
        for box, plates in ((rings(3, ""), 4), (half22(), 5), (railway(), 5), (wolf(), 5),
                            (crossed_bars(), 6), (rush_hour(), 7)):
            for n in range(2, plates + 1):
                found = any(fits(set(c.values()), n) for c in small_codes(box.graph, box.start, n))
                self.assertEqual(found, n == plates, (box.name, n))

    def test_solids(self):
        """The cubes of the proved construction, searched without using the rules."""
        for name in ("rings3", "rings3s", "railway", "wolf", "wolfs", "bars"):
            box = BOXES[name]()
            n, rules = len(box.plates), [tuple((i, v == 1) for i, v in r) for r in box.coded]
            with self.subTest(name):
                self.assertEqual(rod_box.differences(rod_box.proof_box(n, rules), n, rules), [])


if __name__ == "__main__":
    unittest.main()
