# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""Checks of lab/quarter_key.py."""
import sys
import unittest
from dataclasses import replace
from math import asin, cos, sin, sqrt
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parent))

import quarter_key as qk


def frame(axis, t):
    """Unit vectors of the long and the wide blade of a key whose shaft has this direction."""
    down = [0, 0, 1]
    dot = sum(a * b for a, b in zip(axis, down))
    w = [d - dot * a for a, d in zip(axis, down)]
    size = sqrt(sum(x * x for x in w))
    w = [x / size for x in w]                              # steepest direction across the shaft
    h = [axis[1] * w[2] - axis[2] * w[1], axis[2] * w[0] - axis[0] * w[2],
         axis[0] * w[1] - axis[1] * w[0]]                  # level direction across the shaft
    long = [cos(t) * a + sin(t) * b for a, b in zip(h, w)]
    wide = [-sin(t) * a + cos(t) * b for a, b in zip(h, w)]
    return long, wide


class Exact(unittest.TestCase):
    def test_every_stop_holds(self):
        for gap in (200, 300, 400, 500):
            S = qk.Size(gap=gap)
            first, spare = qk.proof(S)
            self.assertGreater(spare, 0)
            self.assertGreater(qk.angle(first), 75)
        self.assertGreater(qk.margin(qk.Size(gap=500)), 500)

    def test_level_push(self):
        for name, spare in qk.plays(qk.Size()).items():
            self.assertGreaterEqual(spare, 500, name)

    def test_bad_sizes_fail(self):
        S = qk.Size()
        for change in ({"long": 9000}, {"wide": 5200}, {"wing": 2500}, {"cross": 5200},
                       {"dock": 9000}, {"disc": 7000, "gap": 500}, {"gap": 800}):
            self.assertIsNone(qk.proof(replace(S, **change)), change)

    def test_lean_moves_marks_by_the_stated_amount(self):
        R = Random(1)
        S = qk.Size(gap=500)
        for _ in range(4000):
            a = R.uniform(-1, 1) * float(qk.lean(S))
            b = R.uniform(-1, 1) * float(qk.dip(S))
            axis = [a, sqrt(1 - a * a - b * b), b]
            t = R.uniform(-.3, 1.75)
            long, wide = frame(axis, t)
            f = R.uniform(-1, 1) * asin(1)
            p, q = S.long * cos(f), S.long * sin(f)
            x = p * long[0] + q * wide[0]
            d = p * long[2] + q * wide[2]
            bound = float(qk.second(S, S.long))
            self.assertLessEqual(abs(x - (p * cos(t) - q * sin(t))), bound)
            self.assertLessEqual(abs(d - (p * sin(t) + q * cos(t))), bound)

    def test_disc_limits_the_lean(self):
        S = qk.Size(gap=500)
        s = float(qk.lean(S)) * 1.001
        q = S.shaft + 2 * S.gap
        x = sqrt(S.disc ** 2 - q * q)
        self.assertGreater(2 * x * s + S.disc_thick * sqrt(1 - s * s), S.disc_thick + 2 * S.gap - 30)


if __name__ == "__main__":
    unittest.main()
