"""Check the one-pass table of Q8 x Q8 on 264 slots, a merged table, and the signed occurrence test."""

from itertools import product
import unittest

import two_quaternions as q


SIGNED = tuple(product((0, 1), range(4)))


def hamilton(a, b):
    """Integer quaternion product, independent of the table used by the constructor."""
    (p, r, s, t), (e, f, g, h) = a, b
    return (p*e-r*f-s*g-t*h, p*f+r*e+s*h-t*g, p*g-r*h+s*e+t*f, p*h+r*g-s*f+t*e)


def vector(a):
    return tuple((-1)**a[0] if k == a[1] else 0 for k in range(4))


class TwoQuaternions(unittest.TestCase):
    def test_all_products_on_264_slots(self):
        first, second = q.kit()
        self.assertEqual(len(first), 264)
        for f in (first, second):
            self.assertEqual(sorted(f), list(range(264)))
        names = {vector(a): a for a in SIGNED}
        table = {(a, b): q.scan(first, second, q.address(a, b)) for a in SIGNED for b in SIGNED}
        self.assertEqual(len(set(table.values())), 64)
        self.assertEqual(table[(0, 0), (0, 0)], tuple(range(264)))
        for (a, b), (c, d) in product(table, repeat=2):
            goal = tuple(names[hamilton(vector(x), vector(y))] for x, y in ((a, c), (b, d)))
            self.assertEqual(q.compose(table[a, b], table[c, d]), table[goal])
        # Two independent central half turns, neither of them visible in the other block.
        left, right = table[(1, 0), (0, 0)], table[(0, 0), (1, 0)]
        self.assertTrue(all((left[i] != i) == (i < 48) for i in range(264)))
        self.assertTrue(all((right[i] != i) == (i >= 48) for i in range(264)))

    def test_periods_and_least_addresses(self):
        sizes = [2*q.period(*row[:3]) for row in (q.FIRST, q.SECOND)]
        self.assertEqual(sizes, [2024, 12402])
        addresses = sorted(q.address(a, b) for a in SIGNED for b in SIGNED)
        self.assertEqual(addresses[:2], [0, 37950])
        self.assertLess(addresses[-1], 2024*12402//2)
        self.assertEqual(len(set(addresses)), 64)
        # One sign period is even and the other is odd, so the second minus one sits at an even place.
        self.assertEqual([s//2 % 2 for s in sizes], [0, 1])
        for row in (q.FIRST, q.SECOND):
            self.assertTrue(all(t % 2 == 0 for t in row[3]+row[4]))

    def test_merged_signs_on_384_slots(self):
        first, second = q.pauli_kit()
        self.assertEqual(len(first), 384)
        table = {}
        for a, turns in product(SIGNED, range(4)):
            value = q.scan(first, second, q.pauli_address(a, turns))
            key = (a[0] + turns//2) % 2, a[1], turns % 2
            self.assertEqual(table.setdefault(key, value), value)
        self.assertEqual(len(set(table.values())), 16)
        for (s, u, e), (r, v, f) in product(table, repeat=2):
            sign, unit = q.times((s, u), (r, v))
            goal = (sign + (e+f)//2) % 2, unit, (e+f) % 2
            self.assertEqual(q.compose(table[s, u, e], table[r, v, f]), table[goal])
        centre = [x for x in table.values() if all(q.compose(x, y) == q.compose(y, x)
                                                   for y in table.values())]
        self.assertEqual(len(centre), 4)
        self.assertEqual(q.compose(table[0, 0, 1], table[0, 0, 1]), table[1, 0, 0])

    def test_move_by_move(self):
        first, second = q.pauli_kit()
        t, a, turns = min((q.pauli_address(a, e), a, e) for a in SIGNED for e in range(4)
                          if (a, e) not in (((0, 0), 0), ((1, 0), 2)))
        back = (q.invert(first), q.invert(second))
        slots = list(range(384))
        for _ in range(t):                      # the rightmost power acts first
            slots = [back[0][i] for i in slots]
            slots = [back[1][i] for i in slots]
        for f in (second, first):
            for _ in range(t):
                slots = [f[i] for i in slots]
        self.assertEqual(tuple(slots), q.scan(first, second, t))
        self.assertNotEqual(slots, list(range(384)))

    def test_signed_occurrence(self):
        """Even addresses against the two conditions Q(w) = 1 and Q(v+w) a nonzero square."""
        for p, x, z in self.odd_coordinates((37, 53)):
            period = q.period(p, x, z)
            self.assertEqual((period % 2, period % 4), (1, period % 4))
            a, b, c = q.controls(p, x, z)
            squares = [q.mul(g, g, p) for g in (a, b, c)]
            self.assertTrue(all(q.order(g, p) % 2 for g in squares))
            seen, row = set(), [q.ONE]*3
            for _ in range(period):
                seen.add(q.mul(q.mul(row[0], row[1], p), row[2], p))
                row = [q.mul(r, g, p) for r, g in zip(row, squares)]
            scale = pow(c[2], -1, p)            # det(v, Zv) for v = (1, 0)
            form = {(u, w): (u*(c[2]*u+c[3]*w) - w*(c[0]*u+c[1]*w))*scale % p
                    for u in range(p) for w in range(p)}
            good = {r*r % p for r in range(1, p)}
            orbit, g = [], q.ONE
            for _ in range(q.order(squares[0], p)):
                orbit.append((g[0], g[2]))
                g = q.mul(g, squares[0], p)
            found = set()
            for g in self.special(p):
                h = q.inverse(g, p)
                for u, w in orbit:
                    e, f = (h[0]*u+h[1]*w) % p, (h[2]*u+h[3]*w) % p
                    if form[e, f] == 1 and form[(e+1) % p, f] in good:
                        found.add(g)
                        break
            self.assertEqual(found, seen)
            self.assertIn(q.negate(q.ONE, p), seen)

    @staticmethod
    def odd_coordinates(primes):
        """Split X of order (p-1)/4, Z generating the nonsplit torus."""
        for p in primes:
            traces = {}
            for x in range(p):
                if (x*x-4) % p:
                    traces.setdefault(q.order((0, p-1, 1, x), p), x)
            yield p, traces[(p-1)//4], traces[p+1]

    @staticmethod
    def special(p):
        for a, b in product(range(p), repeat=2):
            if a:
                i = pow(a, -1, p)
                for c in range(p):
                    yield a, b, c, (1+b*c)*i % p
            elif b:
                for d in range(p):
                    yield a, b, -pow(b, -1, p) % p, d

    def test_order_sixteen_relations(self):
        """Semidihedral and modular groups of order 16 inside merged products, in SL2(97) x SL2(97)."""
        p = 97
        r = next(pow(u, 12, p) for u in range(2, p) if pow(u, 48, p) == p-1)
        turn = (r, 0, 0, pow(r, -1, p))         # order eight
        quarter = q.mul(turn, turn, p)
        flip = (0, p-1, 1, 0)

        def name(x):
            return min(x, tuple(q.negate(y, p) for y in x))

        def times(x, y):
            return name(tuple(q.mul(a, b, p) for a, b in zip(x, y)))

        def generate(*gens):
            out = [name((q.ONE, q.ONE))]
            for x in out:
                out.extend(y for g in gens if (y := times(x, name(g))) not in out)
            return out
        one = name((q.ONE, q.ONE))
        for a, b, exponent in (((turn, quarter), (flip, quarter), 3), ((turn, quarter), (quarter, flip), 5)):
            group = generate(a, b)
            self.assertEqual(len(group), 16)
            a, b = name(a), name(b)
            powers = [one]
            while (c := times(powers[-1], a)) != one:
                powers.append(c)
            self.assertEqual(len(powers), 8)
            self.assertNotIn(b, powers)
            self.assertEqual(times(b, b), one)
            self.assertEqual(times(times(b, a), b), powers[exponent])


if __name__ == "__main__":
    unittest.main()
