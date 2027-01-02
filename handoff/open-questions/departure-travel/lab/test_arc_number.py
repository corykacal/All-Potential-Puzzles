"""Checks of the formulas in research/travel/arc_number.md."""

from math import pi, sqrt
import random
import unittest

from lab.arc_number import flux, hidden, roll, speed, sphere, travel
from lab.polar_average import angle, dot, normal, polar, unit


class ArcNumber(unittest.TestCase):
    def setUp(self):
        self.rng = random.Random(5)

    def test_speed_is_twice_the_visual_speed(self):
        """Formula for the hidden velocity, the moving frame itself and the view from m agree."""
        for _ in range(200):
            mu, zeta, rate = ([self.rng.gauss(0, 1) for _ in range(4)] for _ in range(3))
            v, a = speed(zeta, rate), hidden(mu, zeta, rate)
            full = sqrt(v*v + dot(a, a))
            h = 1e-5
            x, y = (sphere([p + s*h*q for p, q in zip(zeta, rate)]) for s in (-1, 1))
            m = sphere(mu)
            view = angle([p - q for p, q in zip(x, m)], [p - q for p, q in zip(y, m)])/(2*h)
            self.assertAlmostEqual(2*view/full, 1, 3)
            # The pole is the antipode of m. Its line is spanned by (-conj(mu), 1).
            pole = unit([-mu[0], mu[1], mu[2], mu[3], 1, 0, 0, 0])
            frame = angle(polar(x, pole), polar(y, pole))/(2*h)
            self.assertAlmostEqual(2*frame/full, 1, 3)

    def test_mean_over_poles(self):
        """Twice the mean visual speed is 15 pi/32."""
        total, n = 0.0, 60000
        for _ in range(n):
            x, e, m = normal(self.rng, 5), normal(self.rng, 5), normal(self.rng, 5)
            e = unit([a - dot(e, x)*b for a, b in zip(e, x)])
            y = [a - b for a, b in zip(m, x)]
            r2 = dot(y, y)
            total += 2*sqrt(max(0, 1 - dot(y, e)**2/r2)/r2)
        self.assertAlmostEqual(total/n, 15*pi/32, delta=.02)

    def test_flux_turns_over(self):
        """Near p the saturated hidden velocity points along minus u times conj(tau), tau = 1."""
        for d, tol in ((1e-2, .1), (1e-3, .01)):
            for _ in range(5):
                u = [0.0] + normal(self.rng, 3)
                f = flux([d*t for t in u], -d, d, 80000 if d < .005 else 8000)
                self.assertLess(sqrt(sum((x + y)**2 for x, y in zip(f, u))), tol)

    def test_far_part_does_not_notice(self):
        for _ in range(3):
            u = [0.0] + normal(self.rng, 3)
            f = flux([1e-4*t for t in u], .2, .25)
            g = flux([-1e-4*t for t in u], .2, .25)
            self.assertLess(sqrt(sum((x - y)**2 for x, y in zip(f, g))), 1e-2)

    def test_price_of_coming_close(self):
        """The travel jumps by about two pi when the singular point comes close to the route."""
        at, length = travel([0]*4)
        for u in ([0, 1, 0, 0], [0, -1, 0, 0], [0, 0, .6, .8]):
            near, _ = travel([1e-6*t for t in u])
            self.assertAlmostEqual(near - at, 2*pi, delta=.02)

    def test_globe(self):
        """The spin of the polar frame of a globe is cos(theta) phi', and it turns over when the
        pole crosses the route."""
        for _ in range(200):
            z, v = ([self.rng.gauss(0, 1), self.rng.gauss(0, 1), 0, 0] for _ in range(2))
            n = dot(z, z)
            spin = (1 - n)/(1 + n)*(z[0]*v[1] - z[1]*v[0])/n
            self.assertAlmostEqual(roll([0]*4, z, v), spin, 9)
        for side in (1, -1):
            a = roll([0, side*1e-6, 0, 0], [1e-7, 0, 0, 0], [.5, 0, 0, 0])
            self.assertAlmostEqual(a/sqrt(1 + a*a), side, 6)


if __name__ == "__main__":
    unittest.main()
