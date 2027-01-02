"""Finite certificates and examples for research/travel/drive_opt.md."""

from fractions import Fraction as Q
from itertools import product
from math import gcd, hypot, isqrt, sqrt
from unittest import TestCase, main


def root_bounds(x):
    """Rational endpoints enclosing sqrt(x) obtained by integer square root."""
    scale = 10**14
    z = Q(x) * scale**2
    lower = isqrt(z.numerator // z.denominator)
    return Q(lower, scale), Q(lower + 1, scale)


def scalar_bounds(m):
    d = m*m + 2
    return (root_bounds(Q(d, 2)), root_bounds(1 + Q(d, 2)),
            root_bounds(1 + Q((d-m)**2, 2)))


def reversal_certificate(m, cells=64):
    """Lower bound (3) per peak cell, omitting cells certified by Q=1."""
    d = m*m + 2
    (al, ah), (hl, hh), (_, bh) = scalar_bounds(m)

    def q_lower(i):
        t = 1 - Q(i, cells)
        plus = root_bounds(1 + (d*t + m)**2 / 2)[0]
        minus = root_bounds(1 + (d*t - m)**2 / 2)[0]
        return max(0, min(1, ((plus + minus)/2 - ah) / (bh - al)))

    def lambda_lower(z):
        interior = 1 - max(0, 1 - (hl - 1)*z)**2
        return al / (hh - 1) * root_bounds(interior)[0]

    values = [q_lower(j) for j in range(1, cells+1)]
    certificates = []
    for j, k in enumerate(values):
        if k == 1:
            continue
        contributions = (lambda_lower(max(0, q-k)) for q in values[:j])
        certificates.append(k + sum(contributions) / cells)
    return certificates


def odd_case(m):
    d = m*m + 2
    a = sqrt(d/2)
    h = sqrt(1 + d/2)
    b = sqrt(1 + (d-m)**2/2)
    w = (h - a) / (h - 1 + b - a)
    return a, h, b, w, h*(1-w)+w


def crossing_tour(m, n):
    """Yield straight visible increments. Each vertical loop is split at its reset test."""
    if m < 3 or m % 2 == 0 or n < 1:
        raise ValueError("Use odd gain at least three and a positive crossing count.")
    a, h, b, _, _ = odd_case(m)
    passes = max(1, round(n*(b-a)/((h-1)*sqrt(m*m+2))))
    for i in range(2*n):
        if i < n:
            yield 0, Q(1, 2)
            yield 0, Q(1, 2)
        yield Q(1, n), -Q(m, 2*n)
    for _ in range(passes - 1):
        yield 2, -m


def stop_pair(start, stroke):
    x = y = start
    for left, right in zip(stroke, stroke[1:]):
        x = min(1, max(0, x + (right-left)))
        y = min(1, max(0, y - (right-left)))
    return x, y


def no_preview_gain(kernel, bezout):
    """Theorem 4. Requires a shortest integral Bezout row for this primitive kernel."""
    if len(kernel) != len(bezout) or sum(v*a for v, a in zip(kernel, bezout)) != 1:
        raise ValueError("The two rows must have dot product one.")
    d = sum(v*v for v in kernel)
    h = sum(a*a for a in bezout)
    g = gcd(*(a-h*v for v, a in zip(kernel, bezout)))
    return d*h == 1 or g*d >= 2*(h*d-1)


class DriveTests(TestCase):
    def test_reversal_and_scalar_inequalities(self):
        self.assertGreater(min(reversal_certificate(3)), Q("1.05"))
        self.assertGreater(min(reversal_certificate(5)), Q("1.008"))
        (al, ah), (hl, hh), (bl, bh) = scalar_bounds(3)
        self.assertGreater(al**2 * Q(9, 2) / hh**3, Q("1.49"))
        upper = (hh-al)**2/al + (hh-al)*(bh-1)**2/(bl-ah)
        self.assertLess(upper, Q("1.38"))
        for m in (7, 9):
            d = m*m + 2
            (al, ah), (hl, _), (_, bh) = scalar_bounds(m)
            ell_upper = (bh-al)*root_bounds(2)[1]/d
            rhs = 1/(hl+al) + ah*ell_upper/(hl-1)*(1-Q("3.14")/4)
            self.assertLess(rhs, 1 - 1/root_bounds(2)[0])

    def test_finite_witness(self):
        m, n, passes = 3, 50, 33
        tour = list(crossing_tour(m, n))
        self.assertEqual(sum(x for x, _ in tour), 2*passes)
        self.assertEqual(sum(y for _, y in tour), n-m*passes)
        (al, ah), (hl, hh), (bl, _) = scalar_bounds(m)
        dl, dh = root_bounds(11)
        eta_lo = passes*dl/(passes*dl+n)
        eta_hi = passes*dh/(passes*dh+n)
        error_hi = 2*hh*11/(root_bounds(2)[0]*al*n*(bl-ah))
        self.assertLess(error_hi, 1)
        excess = min(eta_lo*(hl-1), (1-eta_hi)*(bl-ah))
        self.assertGreater(eta_lo + (1-eta_hi)*al + excess*(1-error_hi), Q("2.379"))
        self.assertLess(ah, Q("2.346"))

    def test_crossing_programs(self):
        for m in (3, 5, 7, 11, 101):
            a, h, b, w, price = odd_case(m)
            self.assertAlmostEqual(price, (1-w)*a + w*b)
            self.assertLess(a, price)
            self.assertLess(price, h)
            for i in range(301):
                x, y = sqrt((1-i/300)/2), a*sqrt(i/300)
                costs = [hypot(x+t, -x+t, y+m*t) for t in (x, -x, -y)]
                self.assertLessEqual((1-w)*sum(costs[:2])/2 + w*costs[2], price + 1e-10)
            n = 29
            x = y = 0
            midpoints = []
            second_visits = []
            for i, (dx, dy) in enumerate(crossing_tour(m, n)):
                if dx == 0 and i % 3 == 1:
                    midpoints.append((x % 1, y % 1))
                if 3*n <= i < 4*n:
                    second_visits.append((x % 1, y % 1))
                x += dx
                y += dy
            self.assertEqual(midpoints, second_visits)
            self.assertEqual(len(set(midpoints)), n)
            self.assertEqual((x % 1, y % 1), (0, 0))

    def test_general_gear_coordinates(self):
        for r, m in product(range(1, 14), repeat=2):
            if gcd(r, m) != 1:
                continue
            d = 2*r*r + m*m
            h = pow(r, -1, m) if m > 1 else 0
            s = (r*h-1)//m
            shift = round(Q(2*r*s + m*h, d))
            s -= shift*r
            h -= shift*m
            self.assertEqual(r*h-m*s, 1)
            drift = Q(2*r*s + m*h, d)
            self.assertLessEqual(abs(drift), Q(1, 2))
            if r >= 2:
                self.assertGreater(1 + d*d*drift**2/2, 1 + Q(d, 2))
            for x, y, t in ((Q(1, 2), Q(m % 2, 2), Q(h if m % 2 else 1, 2)),
                            (Q(-2), Q(3), Q(1))):
                u, v, w = x+s*y+r*t, -x+s*y+r*t, h*y+m*t
                self.assertTrue(all(z.denominator == 1 for z in (u, v, w)))
                self.assertEqual((u-v, -m*u+r*w), (2*x, y-m*x))
                free = 2*x*x + 2*y*y/d
                self.assertEqual(u*u+v*v+w*w, free + d*(t+drift*y)**2)

    def test_equal_hidden_starts(self):
        steps = tuple(Q(i, 4) for i in range(-4, 5))
        starts = tuple(Q(i, 4) for i in range(5))
        for middle in product(steps, repeat=3):
            stroke = (0, *middle, 0)
            lo, hi = min(stroke), max(stroke)
            recoverable = (lo == 0 or hi == 0) and hi-lo <= Q(1, 2)
            pairs = [stop_pair(b, stroke) for b in starts]
            self.assertEqual(len(set(pairs)) == len(starts), recoverable)
            if recoverable:
                for b, (x, y) in zip(starts, pairs):
                    self.assertEqual(sorted((x, y, x+y-Q(1, 2)))[1], b)

    def test_latched_returns(self):
        # Units of 1/12. Test each legal directed tick. Any concatenation
        # preserves the same state on each revisit, including sign changes.
        def target(b, t):
            return min(12, max(0, b+t)), min(12, max(0, b-t))

        for b, t, sign in product(range(13), range(7), (-1, 1)):
            x, y = target(b, sign*t)[::sign]
            if t < 6:
                moved = min(12, x+1), max(0, y-1)
                self.assertEqual(moved[::sign], target(b, sign*(t+1)))
            if t > 0:
                xx = x if x == 12 and y+2*t > 12 else x-1
                yy = y if y == 0 and x < 2*t else y+1
                self.assertEqual((xx, yy)[::sign], target(b, sign*(t-1)))
        self.assertEqual(target(5, 7), target(7, 7))
        self.assertNotEqual(target(5, 0), target(7, 0))

    def test_preview_gain(self):
        a = (-1, 1, 0)
        self.assertTrue(no_preview_gain((2, 3, 5), a))
        self.assertFalse(no_preview_gain((2, 3, 4), a))
        self.assertTrue(no_preview_gain((0, 0, 1), (0, 0, 1)))
        for m in range(1, 32):
            # Theorem 1 and the even-gain case of Theorem 2 improve on
            # every fixed right inverse for the repeated entry 1.
            self.assertFalse(no_preview_gain((1, 1, m), (1, 0, 0)))
        for m in range(2, 30):
            # Primitive input uses one handle with gear ratios m and 2m.
            self.assertTrue(no_preview_gain((1, m, 2*m), (1, 0, 0)))
        with self.assertRaises(ValueError):
            no_preview_gain((2, 3, 5), (1, 0, 0))


if __name__ == "__main__":
    main()
