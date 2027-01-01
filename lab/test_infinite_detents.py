"""Cross-check travel, exact recovery and the finite-memory approximation."""
from fractions import Fraction as F
from itertools import product
from math import comb
import unittest

if __package__:
    from .convex_words import Gate
    from .infinite_detents import decode, geometry, route, approximate
else:
    from convex_words import Gate
    from infinite_detents import decode, geometry, route, approximate


def strings(n):
    return map(''.join, product('01', repeat=n))


class EightSlots(unittest.TestCase):
    def test_geometry_and_optima(self):
        gate = Gate(**geometry())  # checks separation by hull intersection
        for pts in gate.windows:
            twice_area = sum(x*v - y*u for (x, y), (u, v)
                             in zip(pts, pts[1:] + pts[:1]))
            self.assertEqual(abs(twice_area), F(1, 4))
            self.assertTrue(all(0 <= z <= 4 for p in pts for z in p))
        for bits in ('0', '1', '10000', '00001', '01010', '11111', '010011001'):
            with self.subTest(bits=bits):
                path = route(bits)
                lp = gate.solve(path['word'])
                self.assertEqual(lp['costs'], (path['price'],))
                self.assertEqual(lp['poses'], path['poses'])

    def test_challenge(self):
        left = route('10000')
        right = route('00001')
        self.assertEqual(sorted(left['word']), sorted(right['word']))
        self.assertEqual(left['price'], F(14507, 512))
        self.assertEqual(right['price'], F(7279, 256))
        self.assertLess(left['price'], F(142, 5))
        self.assertGreater(right['price'], F(142, 5))

    def test_birth_counts_decode_and_gap(self):
        for n in (1, 5, 9):
            prices, balanced, final_y = set(), [], set()
            for bits in strings(n):
                path = route(bits)
                price = path['price']
                prices.add(price)
                final_y.add(path['poses'][-1][1])
                if bits[0] == '1':
                    self.assertEqual(price.denominator, 2**(2*n-1))
                q = bits[::2].count('1') - bits[1::2].count('1')
                if q == 0:
                    balanced.append(price)
                digits = sum(int(b) * 4**i for i, b in enumerate(bits))
                t = F(1, 3) + (F(2, 3) + digits) / (4**n)
                self.assertEqual(price, 3*n + 12 + F(2, 5)*(2 + q + t))
                self.assertEqual(decode(n, price), bits)
                for sign in (-1, 1):
                    self.assertEqual(decode(n, price + F(99*sign, 100*4**n)), bits)
            self.assertEqual(len(prices), 2**n)
            self.assertEqual(len(final_y), 2**n)
            self.assertEqual(len(balanced), comb(n, n // 2))
            self.assertLessEqual(max(balanced) - min(balanced), F(1, 5))
            ordered = sorted(prices)
            gap = min(y - x for x, y in zip(ordered, ordered[1:]))
            self.assertEqual(gap, F(2, 4**n))

    def test_ambiguous_and_invalid(self):
        middle = (route('00000')['price'] + route('11000')['price']) / 2
        for n, price in ((5, middle), (5, 27), (2, 12), (1, 17)):
            with self.assertRaises(ValueError):
                decode(n, price)
        for bits in ('', '2', '01', '0000'):
            with self.assertRaises(ValueError):
                route(bits)

    def test_truncated_state(self):
        for bits in strings(9):
            price = route(bits)['price']
            for m in range(11):
                error = abs(approximate(bits, memory=m) - price)
                self.assertLessEqual(error, F(2, 15 * 4**m))
                if m > 9:
                    self.assertEqual(error, 0)

    def test_continuation_changes_price_differences(self):
        # Independent witness pairs for the deterministic state lower bound.
        for m in (1, 4, 7, 9):
            values = []
            for suffix in strings(m):
                bits = '0'*(9-m) + suffix
                base = route(bits)['price']
                extended = route(bits + '0000')['price']
                values.append(extended - base)
            values.sort()
            gap = min(y - x for x, y in zip(values, values[1:]))
            self.assertGreater(gap, F(4, 15*4**m) * (1 - F(1, 256)))

    def test_rational_slopes(self):
        for r in (F(1, 3), F(1, 2), F(2, 3), F(5, 6)):
            alpha = (1-r)/3
            gate = Gate(**geometry(r))
            path = route('11001', r)
            lp = gate.solve(path['word'])
            self.assertEqual(lp['costs'], (path['price'],))
            self.assertEqual(lp['poses'], path['poses'])
            prices = set()
            step = 2 * alpha / r.denominator**4
            zero = route('00000', r)['price']
            for bits in strings(5):
                price = route(bits, r)['price']
                prices.add(price)
                self.assertEqual(((price-zero) / step).denominator, 1)
                self.assertEqual(decode(5, price + step * F(49, 100), r), bits)
                for m in (1, 3, 6):
                    suffix = approximate(bits, r, memory=m)
                    self.assertLessEqual(abs(suffix-price), 2*r**(m+1)/(3*(1+r)))
                for grid in (1, 10, 1000):
                    quantized = approximate(bits, r, grid=grid)
                    self.assertLessEqual(abs(quantized-price), r/(3*grid*(1-r*r)))
            self.assertEqual(len(prices), 32)
            if r.numerator == 1:
                self.assertIn(zero + step, prices)

    def test_detent_excess_bound(self):
        # Minimize over the four corners per opening by direct dynamic programming.
        def distance(p, q):
            return sum(abs(a - b) for a, b in zip(p, q))

        for r in (F(1, 4), F(1, 2), F(2, 3)):
            windows = geometry(r)['windows']
            for bits in strings(5):
                path = route(bits, r)
                costs = {(0, 0): F(0)}
                for i, (label, target) in enumerate(zip(path['word'], path['poses'])):
                    axis = 1 - i % 2
                    costs = {
                        p: min(c + distance(q, p) for q, c in costs.items())
                        - 2*(1-r)**2*abs(target[axis] - p[axis])
                        for p in windows[label-1]
                    }
                lower = 7 + min(c + distance(q, (0, 0)) for q, c in costs.items())
                self.assertGreaterEqual(lower, path['price'])

    def test_irrational_collision(self):
        # Evaluate Q + discounted bits in Z[r], using r**2 = 1-r.
        def code(bits):
            a = b = 0
            for bit in bits:
                a, b = b, a + int(bit) - b
            return a + bits[::2].count('1') - bits[1::2].count('1'), b

        self.assertEqual(code('110110000'), code('001001000'))


if __name__ == '__main__':
    unittest.main()
