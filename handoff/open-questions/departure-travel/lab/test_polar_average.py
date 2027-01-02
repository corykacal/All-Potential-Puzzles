"""Checks of the steps in research/travel/polar_average.md."""

from math import cos, pi, sin, sqrt
import random
import unittest

from lab.polar_average import (angle, beta_value, circle, dot, loop, mean_distance, normal, over,
                               pair, point, polar, radial, scale, two_point)


class PolarAverage(unittest.TestCase):
    def setUp(self):
        self.rng = random.Random(7)

    def test_weight(self):
        self.assertAlmostEqual(radial(lambda r: 1), 1, 6)
        self.assertAlmostEqual(radial(lambda r: sqrt(1 + r*r)), 15*pi/32, 5)
        self.assertAlmostEqual(beta_value(), 15*pi/32, 12)
        for a in (0, .3, 1, 2.5):
            self.assertAlmostEqual(radial(lambda r: mean_distance(a, r)), sqrt(1 + a*a), 5)

    def test_projection_identity(self):
        for _ in range(3):
            p, q = normal(self.rng, 8), normal(self.rng, 8)
            self.assertAlmostEqual(two_point(p, q, self.rng, 20000), angle(p, q), delta=.03)

    def test_circle_labels(self):
        """One real plane serves every centre on the circle, and it turns over after a lap."""
        n = 24
        for _ in range(20):
            c, e, f, r = circle(*(normal(self.rng, 5) for _ in range(3)))
            at = lambda t: [x + r*(cos(t)*y + sin(t)*z) for x, y, z in zip(c, e, f)]
            base = at(-.01)
            line = over([-t for t in base])
            real = [polar(at(2*pi*i/n), line) for i in range(n)]
            # Unit speed of the real line is half the reciprocal of the radius.
            for i in range(n - 1):
                self.assertAlmostEqual(angle(real[i], real[i+1]), pi/n, 9)
            self.assertAlmostEqual(angle(real[-1], [-t for t in real[0]]), pi/n, 9)
            labels = [normal(self.rng, 4) for _ in range(n)]
            vector = [scale(a, k) for a, k in zip(real, labels)]
            self.assertGreaterEqual(loop(labels), pi - 1e-9)
            for i in range(n):
                # z sits between points i-1 and i. The arc from i to i-1 the long way avoids it.
                v = over([-t for t in at(2*pi*(i - .5)/n)])
                for j in range(1, n):
                    a, b = (i + j - 1) % n, (i + j) % n
                    flip = -1 if b == 0 else 1
                    self.assertAlmostEqual(angle(pair(v, vector[a]), pair(v, vector[b])),
                                           angle(labels[a], [flip*t for t in labels[b]]), 6)

    def test_offset_radius(self):
        """The circle through x and z tangent to e has radius 1/sqrt(1+|eta|^2)."""
        for _ in range(20):
            x, z, e = (normal(self.rng, 5) for _ in range(3))
            e = [a - dot(e, x)*b for a, b in zip(e, x)]
            s = sqrt(dot(e, e))
            e = [t/s for t in e]
            y = [cos(1e-4)*a + sin(1e-4)*b for a, b in zip(x, e)]
            image = [(a - dot(x, z)*b)/(1 - dot(x, z)) for a, b in zip(z, x)]
            eta2 = dot(image, image) - dot(image, e)**2
            self.assertAlmostEqual(circle(x, y, z)[3]*sqrt(1 + eta2), 1, 2)

    def test_polar_speed(self):
        """Direct average of the polar frame at short distance."""
        h, total, n = 1e-3, 0.0, 40000
        pole = [1.0] + [0.0]*7
        for _ in range(n):
            x, e = normal(self.rng, 5), normal(self.rng, 5)
            e = [a - dot(e, x)*b for a, b in zip(e, x)]
            s = sqrt(dot(e, e))
            y = [cos(h)*a + sin(h)*b/s for a, b in zip(x, e)]
            total += 2*angle(polar(x, pole), polar(y, pole))/h
        self.assertAlmostEqual(total/n, 15*pi/32, delta=.03)

    def test_label_near_singular_point(self):
        """The first column is the smooth vector (Z, 1) times the opposite direction quaternion."""
        for _ in range(20):
            z = [self.rng.gauss(0, 1) for _ in range(4)]
            size = sqrt(dot(z, z))
            n = sqrt(1 + size*size)
            smooth = [t/n for t in z] + [1/n, 0, 0, 0]
            column = scale(smooth, [z[0]/size] + [-t/size for t in z[1:]])
            want = polar(point(smooth), [1.0] + [0.0]*7)
            for a, b in zip(column, want):
                self.assertAlmostEqual(a, b, 9)

    def test_great_circle(self):
        """The cost tends to length plus one sudden half-turn from below."""
        n, costs = 20000, []
        for gap in (pi/2, .01, .0025):
            # Pole opposite to a singular point at distance gap from the circle.
            pole = over([-cos(gap), 0, -sin(gap), 0, 0])
            row = [polar([cos(2*pi*i/n), sin(2*pi*i/n), 0, 0, 0], pole) for i in range(n)]
            chord = lambda a, b: sqrt(sum((s - t)**2 for s, t in zip(a, b)))
            costs.append(2*sum(chord(row[i-1], row[i]) for i in range(n)))
        self.assertAlmostEqual(costs[0], 2*sqrt(2)*pi, 4)
        self.assertLess(costs[1], costs[2])
        self.assertLess(costs[2], 4*pi)
        # The saving of a nearby singular point shrinks like the square root of the gap.
        self.assertAlmostEqual((4*pi - costs[1])/(4*pi - costs[2]), 2, delta=.1)

    def test_point(self):
        w = normal(self.rng, 8)
        self.assertAlmostEqual(dot(point(w), point(w)), 1, 12)
        self.assertAlmostEqual(dot(point(over(point(w))), point(w)), 1, 9)


if __name__ == "__main__":
    unittest.main()
