"""Outward-rounded checks for research/travel/frame_exact.md. About five seconds."""

from decimal import Decimal as D
import unittest

from lab import frame_exact_interval as fi


class FrameExactInterval(unittest.TestCase):
    def test_four_inequalities(self):
        self.assertGreater(fi.balance_lower("0.86"), 0)
        self.assertGreater(fi.balance_lower("1.04", only_loss=True), D("-0.036"))
        small, large = fi.excess(D("0.02")), fi.excess(D("0.85"))
        self.assertGreater(small.lo, D("3.87"))
        self.assertLess(large.hi, D("0.81"))
        # Second and third case: 0.02 (g(0.02) - g(0.85)) > 0.061 and y > 0.
        self.assertGreater(D("0.02") * (small.lo - large.hi), D("0.061"))
        self.assertGreater(small.lo, 4 * large.hi)

    def test_known_values(self):
        # g(pi/4) = 2 pi (2 E(1/sqrt 2)/pi - 1/sqrt 2) with E from tables.
        g = fi.excess(D("0.78539816339744830961566"))
        want = 4 * D("1.35064388104767550") - 2 * D("3.14159265358979324") * D("0.70710678118654752")
        self.assertLess(abs(g.lo - want), D("1e-15"))
        self.assertLess(g.hi - g.lo, D("1e-18"))


if __name__ == "__main__":
    unittest.main()
