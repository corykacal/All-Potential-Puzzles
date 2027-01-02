"""Rational certificates for the strict decimal bounds in research/travel/frame_price.md."""

from fractions import Fraction as Q
from math import comb, factorial, isqrt
import unittest


PI_LO = Q(314159265358979, 10**14)
PI_HI = PI_LO + Q(1, 10**14)
A = Q(64, 100)
BINS = (28, 83, 134, 181, 223, 257, 285, 306, 321, 331,
        339, 344, 347, 350, 352, 353, 354, 355, 356, 356)


def atan_partial(x, terms):
    """Alternating expansion at a positive rational x below 1."""
    return sum((-1)**j * x**(2*j + 1) / (2*j + 1) for j in range(terms))


def g_bounds(z):
    """Outward bounds on sqrt(1 - z²) by an integer square root."""
    scale = 10**15
    scaled = scale**2 * (1 - z*z)
    floor = isqrt(scaled.numerator // scaled.denominator)
    return Q(floor, scale), Q(floor + 1, scale)


def penalty_upper(z):
    """Upper bound on R(z), rearranged with all positive coefficients."""
    g_lo, g_hi = g_bounds(A)
    h = g_hi - (g_bounds(A + z)[0] + g_bounds(A - z)[0]) / 2
    h2 = z**2 / (2 * g_lo**3)
    h4 = (1 + 4*A**2) * z**4 / (8 * g_lo**7)
    h6 = (1 + 12*A**2 + 8*A**4) * z**6 / (16 * g_lo**11)
    return (h / 8 + (4 / PI_LO**2 - Q(1, 8)) * h2
            + (64 / (3 * PI_LO**4) - Q(1, 8)) * h4
            + (729 / (5 * PI_LO**6) - Q(1, 8)) * h6)


def four_sphere_lower():
    """Integrate the bins against a Taylor polynomial and subtract uniform error."""
    # Degree 27 cosine polynomial, including the zero coefficient of degree 27.
    coefficients = [(-1)**j * PI_LO**(2*j) / factorial(2*j) for j in range(14)]
    coefficients[0] += 1
    error = (PI_HI - PI_LO) + PI_HI**28 / factorial(28)
    bound = A + g_bounds(A)[0]
    for i, value in enumerate(BINS):
        left, right = Q(i, len(BINS)), Q(i + 1, len(BINS))
        z = Q(value, 1000)
        penalty = penalty_upper(z)
        # |z*t - penalty| <= 1 throughout each interval.
        if not (0 <= penalty <= 1 and 0 <= z <= 1 - A):
            raise ValueError("Coefficient outside the certified interval")
        for j, coefficient in enumerate(coefficients):
            p = 2*j + 1
            mass = (right**p - left**p) / p
            moment = (right**(p+1) - left**(p+1)) / (p+1)
            bound += coefficient * (z * moment - penalty * mass)
    return bound - error


def globe_bounds():
    """Integrate binomial truncations against even trigonometric moments."""
    lower, upper = Q(1), Q(1)
    for j in range(1, 129):
        moment = Q(comb(2*j, j), 4**j)
        upper -= moment**3 / (2*j - 1)
        if j <= 30:
            lower -= moment**2 * (-PI_LO**2 / 12)**j / (2*j - 1)
    return lower, upper * PI_HI / 2


class FramePrice(unittest.TestCase):
    def test_pi_bracket(self):
        # Machin's identity and opposite pairs of alternating bounds.
        lo = 16 * atan_partial(Q(1, 5), 16) - 4 * atan_partial(Q(1, 239), 7)
        hi = 16 * atan_partial(Q(1, 5), 17) - 4 * atan_partial(Q(1, 239), 6)
        self.assertLess(PI_LO, lo)
        self.assertLess(lo, hi)
        self.assertLess(hi, PI_HI)

    def test_quaternionic_price(self):
        self.assertEqual(len(BINS), 20)
        lower = four_sphere_lower()
        upper = 15 * PI_HI / 32
        self.assertGreater(lower, Q("1.4632"))
        self.assertLess(lower, upper)
        self.assertLess(upper, Q("1.4727"))
        self.assertLess(upper / lower, Q("1.01"))

    def test_globe_price(self):
        lower, upper = globe_bounds()
        self.assertGreater(lower, Q("1.1815"))
        self.assertLess(lower, upper)
        self.assertLess(upper, Q("1.3228"))


if __name__ == "__main__":
    unittest.main()
