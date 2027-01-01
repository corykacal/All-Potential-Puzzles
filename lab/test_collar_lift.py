"""Check formulas used to lift a path immediately from an arbitrary pose."""
from fractions import Fraction as F
from itertools import product
import unittest


def fold(u, v):
    return u - (1-u)*abs(v), u*v


def extent(v):
    """Compute the three half-extents directly from the Cayley rotation."""
    d = sum(x*x for x in v)
    values = []
    for i in range(3):
        a, b, c = v[i:] + v[:i]
        row = (1-d+2*a*a, 2*(a*b-c), 2*(a*c+b))
        assert sum(x*x for x in row) == (1+d)**2
        values.append(sum(map(abs, row))/(1+d))
    return values


class CollarLift(unittest.TestCase):
    def test_reset_keeps_the_reading(self):
        samples = range(7)
        for a, b, c, d in product(samples, samples, range(-4, 5), samples):
            t, u, v, s = F(a, 7), F(b, 7), F(c, 2), F(d, 6)
            x, y = fold(u, v)
            h = (x-t)/(1-t)
            ratio = (1-u)/(1-t)
            if u:
                self.assertEqual(ratio, (1-h)/(1+abs(y)/u))
            updated = (1-s)*h/((1-s)+s*ratio)
            self.assertLess(updated, 1)
            middle = (1-s)*t + s*u
            self.assertEqual((middle+(1-middle)*updated, (1-s)*y),
                             fold(u, (1-s)*v))

    def test_seam(self):
        for h, e in product((F(-3), F(0), F(3, 4)), range(-4, 5)):
            for u in (F(99, 100), F(999, 1000), F(1)):
                t = 1 - (1-u)*(1+abs(e)/u)/(1-h)
                self.assertTrue(0 < t <= 1)
                self.assertEqual(fold(u, e/u), (t+(1-t)*h, e))

    def test_cube_exit(self):
        for point in product(range(-2, 3), repeat=3):
            if max(map(abs, point)) != 2:
                continue
            old = [1]*3
            for k in range(1, 9):
                new = extent(tuple(F(k*x, 256) for x in point))
                self.assertGreater(max(new), max(old))
                self.assertTrue(all(x <= y for x, y in zip(old, new)))
                old = new
            self.assertGreater(max(old), F(17, 16))

    def test_disk_boundary_parameter(self):
        for z, a, b in product((1+0j, -1j, .6+.8j),
                               (0j, .11+.04j, -.1j), (1e-6, -1e-6)):
            w0 = (z+a)/(1+a.conjugate()*z)
            w = w0*(1+b*1j)/abs(1+b*1j)
            error = w-z-(a-w*z*a.conjugate())
            c = a+error/2
            self.assertLess(abs((z+c)/(1+c.conjugate()*z)-w), 1e-12)


if __name__ == "__main__":
    unittest.main()
