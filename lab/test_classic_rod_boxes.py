"""Full searches for lab/classic_rod_boxes.py. Run: python -B lab/test_classic_rod_boxes.py"""
import unittest

from classic_rod_boxes import BOXES, row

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
        for name in TABLE:
            if name == "slide23":
                continue
            box = BOXES[name]()
            for i in range(len(box.coded)):
                less = BOXES[name]()
                del less.coded[i]
                with self.subTest(name, rod=i), self.assertRaises((AssertionError, KeyError)):
                    less.check()


if __name__ == "__main__":
    unittest.main()
