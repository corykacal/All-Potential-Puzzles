"""Exact checks of the open-face collar and physical dimension counts."""

from fractions import Fraction as F
from itertools import product
from unittest import TestCase, main


def norm(v):
    return max(map(abs, v))


def encode(s, y, a):
    return (s+a)/(1+a), tuple(z/max(a, s) for z in y)


def decode(tau, v, a):
    s = (1+a)*tau-a
    return s, tuple(z*max(a, s) for z in v)


def allowed(s, y, a):
    t = max(abs(s), norm(y))
    return t < a or (t <= 1 and s == t and norm(y) < t)


class OpenFace(TestCase):
    def test_sphere_and_face(self):
        grid = [F(i, 4) for i in range(-4, 5)]
        for a in [F(1, 4), F(1, 2), F(3, 4)]:
            for s, u, w in product(grid, repeat=3):
                y = (u, w)
                tau, v = encode(s, y, a)
                legal = 0 < tau <= 1 and norm(v) < 1
                self.assertEqual(legal, allowed(s, y, a))
                if legal:
                    self.assertEqual(decode(tau, v, a), (s, y))
            # The first excluded south pole would hit the unavailable endpoint.
            self.assertEqual(encode(-a, (F(0), F(0)), a)[0], 0)
            self.assertFalse(allowed(-a, (F(0), F(0)), a))
            # At the other cut rim the side of the cube is also unavailable.
            self.assertEqual(encode(a, (a, F(0)), a)[1][0], 1)
            self.assertFalse(allowed(a, (a, F(0)), a))

    def test_actual_controls_and_signs(self):
        for k, a in product([1, 4, 10, 16], [F(1, 3), F(1, 2), F(2, 3)]):
            for j in range(1, 25):
                tau = F(j, 24)
                v = tuple(F((i+j) % 17-8, 9) for i in range(k))
                s, y = decode(tau, v, a)
                self.assertTrue(allowed(s, y, a))
                self.assertEqual(encode(s, y, a), (tau, v))
                flip = lambda x: (-x[0], *x[1:])
                self.assertEqual(decode(tau, flip(v), a), (s, flip(y)))
                if tau == 1:
                    self.assertEqual((s, y), (1, v))
            zero = (F(0),)*k
            self.assertEqual(decode(a/(1+a), zero, a), (0, zero))

    def test_many_returns(self):
        # Opposite hidden directions on shrinking boundary excursions.
        a = F(1, 2)
        previous = F(1)
        for j in range(1, 17):
            t = F(1, 2**(j+1))
            s, y = F(0), ((-1)**j*t, F(0), F(0), F(0))
            tau, v = encode(s, y, a)
            self.assertEqual(tau, a/(1+a))
            self.assertLess(norm(v), previous)
            self.assertEqual(max(abs(s), norm(y)), t)
            self.assertEqual(decode(tau, v, a), (s, y))
            previous = norm(v)

    def test_counts(self):
        for d, q in product(range(1, 20), range(61)):
            minimum = (d+q+6)//6
            self.assertLess(6*(minimum-1), d+q+1)
            self.assertGreaterEqual(6*minimum-d, q+1)
            if d == 2:
                with_contraction = (q+9)//6
                self.assertEqual(with_contraction-minimum, int(q % 6 == 3))

    def test_three_planar_stations(self):
        e_x, e_z = (1, 0, 0), (0, 0, 1)
        for x, y, u, v, r, s in product((-1, F(1, 3), 2), repeat=6):
            a, b, c = y-s, r-x, u-y
            d = v+b

            def station(i, j, k):
                return x+b*k-c*j, y+c*i-a*k, d+a*j-b*i

            self.assertEqual(station(0, 0, 0)[:2], (x, y))
            self.assertEqual(station(*e_x)[1:], (u, v))
            self.assertEqual(station(*e_z)[:2], (r, s))

    def test_mixed_products(self):
        for m, b, q, extra in product(range(1, 13), range(12), range(25), (1, 2)):
            d = 2*m+b
            for h in range(m+1):
                count = (d+max(h, q+extra)+5)//6
                self.assertGreaterEqual(3*count, m)
                self.assertGreaterEqual(6*count-2*m-h, b)
                self.assertGreaterEqual(6*count-d, q+extra)
                self.assertLess(6*(count-1)-d, max(h, q+extra))

    def test_projective_relation(self):
        # Each pair (r,mask) denotes u^r times a square-free monomial
        # in the circle classes. Equal terms cancel in characteristic two.
        for m, b in product(range(1, 8), (0, 1, 4)):
            d = 2*m+b
            terms = {(d-1, 0)}
            for _ in range(m):
                next_terms = set()
                for power, mask in terms:
                    if power+1 < d:
                        next_terms ^= {(power+1, mask)}
                    else:
                        for subset in range(1, 1 << m):
                            if not subset & mask:
                                next_terms ^= {(d-subset.bit_count(), mask | subset)}
                terms = next_terms
            self.assertIn((d-1, (1 << m)-1), terms)


if __name__ == '__main__':
    main()
