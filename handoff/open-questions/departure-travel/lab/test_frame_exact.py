"""Checks for research/travel/frame_exact.md. About one second."""

from decimal import Decimal as D
import unittest

from lab import frame_exact as fe


class FrameExact(unittest.TestCase):
    def test_balance(self):
        self.assertGreater(fe.balance_lower(D("0.86")), D("0.002"))
        self.assertGreater(fe.balance_lower(D("1.04"), only_loss=True), D("-0.036"))

    def test_slack(self):
        # A lower bound on G(0.02) - 0.02 g(0.85), since g decreases.
        slack = D("0.02") * (fe.excess(D("0.02")) - fe.excess(D("0.85")))
        self.assertGreater(slack, D("0.06"))

    def test_blocked(self):
        self.assertGreater(fe.excess(D("0.02")), 4 * fe.excess(D("0.85")) + D("0.6"))

    def test_value(self):
        self.assertLess(abs(fe.factor() - fe.closed_form()), D("1e-8"))
        self.assertLess(abs(fe.closed_form() - D("1.3226930981354701")), D("1e-15"))

    def test_mean_against_sum(self):
        # The periodic midpoint sum converges exponentially at a moderate angle.
        t, n = D("0.9"), 64
        c, s = fe.cos_sin(t)
        total = sum((s*s + c*c*fe.cos_sin((2*k + 1)*fe.PI/(4*n))[0]**2).sqrt()
                    for k in range(n)) / n
        self.assertLess(abs(total - fe.mean_root(t)), D("1e-25"))


if __name__ == "__main__":
    unittest.main()
