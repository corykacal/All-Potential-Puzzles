"""Checks for research/travel/six_marks.md. Run: python3 -B lab/test_six_marks.py"""
import pathlib
import subprocess
import tempfile
import unittest

from six_marks import SMALL, best, formula, layouts, optimum, replay, six_best


class SixMarks(unittest.TestCase):
    def test_exact_minimum(self):
        """Every layout is played. No gap argument is used."""
        least = {9: 9, 10: 10, 11: 10}
        self.assertFalse([g for n in range(6, 9) for g in layouts(n)])
        for n in range(9, 19):
            cost = {g: optimum(g) for g in layouts(n)}
            low = min(cost.values())
            self.assertEqual(low, least.get(n, formula(n)))
            if n == 16:
                self.assertEqual({g for g in cost if cost[g] == low}, six_best(5))

    def test_five_marks(self):
        rows = {8: 8, 9: 9, 10: 10, 11: 10, 12: 10, 13: 10, 14: 12, 15: 10, 16: 12}
        for n, low in rows.items():
            self.assertEqual(min(map(optimum, layouts(n, 5))), low)

    def test_sweep(self):
        """The sweep separates all settings at cost exactly 2h, for every n in the range."""
        for n in range(16, 161):
            h = (n+3)//4 + 1
            g = best(n)
            self.assertEqual(sum(g), n)
            self.assertEqual(replay(g, h), {2*h})
            self.assertEqual(2*h, formula(n))

    def test_sweep_family(self):
        for h in range(5, 10):
            for a in range(2, h+1):
                for b in range(2, h+1):
                    for c in range(2, h+1):
                        for d in range(2, h+1):
                            if len({a, b, c, d}) == 4:
                                self.assertEqual(replay((1, a, b, 1, c, d), h), {2*h})

    def test_small_layouts(self):
        for n, g in SMALL.items():
            self.assertEqual(sum(g), n)
            self.assertEqual(optimum(g), formula(n))

    def test_second_program(self):
        """The compiled search, without its gap test, agrees through 26 sites."""
        here = pathlib.Path(__file__).with_name("six_marks.cpp")
        with tempfile.TemporaryDirectory() as tmp:
            exe = str(pathlib.Path(tmp) / "six")
            subprocess.run(["g++", "-O2", "-o", exe, str(here)], check=True)
            for mode in ("all", "gaps"):
                text = subprocess.run([exe, "6", "12", "26", mode], check=True,
                                      capture_output=True, text=True).stdout
                for line in text.split("\n")[:-1]:
                    n, cost, _, wins = map(int, line.split()[:4])
                    self.assertEqual(cost, formula(n))
                    if n % 4 == 0 and n >= 16:
                        self.assertEqual(wins, 6)


if __name__ == "__main__":
    unittest.main()
