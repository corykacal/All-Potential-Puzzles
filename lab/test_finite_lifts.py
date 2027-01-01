"""Exact samples of the finite family construction, not a topology proof."""
from fractions import Fraction as F
from unittest import TestCase, main


def direction(a):
    """Wind once per dyadic annulus on the punctured interval."""
    assert 0 < a <= 1
    while a < F(1, 2):
        a *= 2
    u = 8*a - 4
    if u <= 1:
        return 1, 2*u-1
    if u <= 2:
        return 3-2*u, 1
    if u <= 3:
        return -1, 5-2*u
    return 2*u-7, -1


def lift(a, t):
    # Reading in [0, 1/2], so the profile min(x,1-x) is just x.
    x = (a*(1-t)+t)/2
    s = a+(1-a)*t/a if t < a else F(1)
    return x, tuple(x*u for u in direction(s))


class FiniteLifts(TestCase):
    def test_accumulating_turns(self):
        # The original normalized directions have no continuous extension.
        self.assertEqual(lift(0, 0), (0, (0, 0)))
        for j in range(21):
            b = F(1, 2**j)
            self.assertEqual(direction(b), (1, -1))
            self.assertEqual(direction(3*b/4), (-1, 1))
            for i in range(5):
                a = b*(4+i)/8
                self.assertEqual(lift(a, 0)[1], tuple(a*u/2 for u in direction(a)))
                for t in (a/2, a, min(2*a, F(1)), F(1)):
                    x, z = lift(a, t)
                    self.assertEqual(max(map(abs, z)), min(x, 1-x))
                    self.assertLessEqual(max(map(abs, z)), (a+t)/2)
                    if t >= a:
                        self.assertEqual(z, (x, -x))

    def test_full_duration_would_fail(self):
        # The vulnerable points are (0,t) for fixed t>0.
        # A homotopy that completes at t=1 regardless of a misses them.
        t = F(3, 4)
        for j in range(3, 18):
            a = F(1, 2**j)
            x, z = lift(a, t)
            self.assertEqual(z, (x, -x))
            bad = direction(a+(1-a)*t)
            self.assertEqual(bad[1], 1-4*a)
            self.assertGreater(x*bad[1]-lift(0, t)[1][1], F(1, 2))


if __name__ == "__main__":
    main()
