"""Independent permutation checks for research/words/power_single.md.

All products use the rightmost permutation first. No external field library.
"""
from itertools import permutations, product
from math import gcd
import unittest


def mul(*rows):
    out = rows[-1]
    for row in reversed(rows[:-1]):
        out = tuple(row[i] for i in out)
    return out


def inverse(row):
    out = [None]*len(row)
    for i, j in enumerate(row):
        out[j] = i
    return tuple(out)


def scans(x, y, z, count):
    """Read consecutive full outputs by advancing each base one step."""
    a = b = c = tuple(range(len(x)))
    for _ in range(count):
        yield mul(a, b, c)
        a, b, c = mul(a, x), mul(b, y), mul(c, z)


class SmallField:
    """Represent F_(q^2) by low-to-high base-p digits of a polynomial."""
    def __init__(self, p, r):
        self.p = p
        self.q = p**r
        size = self.q**2
        self.points = range(size)
        # Try z^(2r) = b. A single cycle under multiplication by z
        # on every nonzero residue proves the quotient is a field.
        for b in self.points:
            if b % p == 0:
                continue
            row = []
            for s in self.points:
                lead, value = divmod(s*p, size)
                for _ in range(lead):
                    value = self.add(value, b)
                row.append(value)
            seen = set()
            u = 1
            while u not in seen:
                seen.add(u)
                u = row[u]
            if u == 1 and len(seen) == size-1:
                self.alpha = tuple(row)
                return
        raise AssertionError("no primitive polynomial")

    def add(self, a, b):
        d, out = 1, 0
        while a or b:
            a, i = divmod(a, self.p)
            b, j = divmod(b, self.p)
            out += d*((i+j) % self.p)
            d *= self.p
        return out

    def times(self, a, b):
        result = 0
        while a:
            a, i = divmod(a, self.p)
            for _ in range(i):
                result = self.add(result, b)
            b = self.alpha[b]
        return result

    def controls(self, exponent=1):
        x = tuple(self.points)
        for _ in range(exponent):
            x = mul(self.alpha, x)
        y = []
        for s in self.points:
            for _ in range(self.q-1):
                s = x[s]
            y.append(self.add(s, 1))
        return x, tuple(y)

    def trace_answers(self):
        """Evaluate v(1+Tr(c alpha^t)) via the two scalar equations."""
        a = self.alpha[1]
        b = 1
        for _ in range(self.q):
            b = self.times(b, a)
        c = next(u for u in self.points if
                 self.add(self.times(b, u), b) == self.add(self.times(a, u), 1))
        v = next(u for u in self.points if self.times(b, u) == self.add(u, a))
        answers = []
        z = c
        for _ in self.points:
            w = 1
            for _ in range(self.q):
                w = self.times(w, z)
            answers.append(self.times(v, self.add(1, self.add(z, w))))
            z = self.alpha[z]
        return answers, v


class SingleScan(unittest.TestCase):
    def test_relabeling(self):
        # The unique fixed point of X gives a canonical start. First-discovery
        # order using the two labeled controls then removes all slot names.
        for p, r in [(3, 1), (2, 2), (2, 3), (3, 2)]:
            field = SmallField(p, r)
            order = field.q**2-1
            kits = {}
            for i in range(1, order):
                if gcd(i, order) != 1:
                    continue
                x, y = field.controls(i)
                slots = [s for s, t in enumerate(x) if s == t]
                self.assertEqual(slots, [0])
                new = {0: 0}
                code = []
                for s in slots:
                    for t in (x[s], y[s]):
                        if t not in new:
                            new[t] = len(slots)
                            slots.append(t)
                        code.append(new[t])
                self.assertEqual(len(slots), order+1)
                kits.setdefault(tuple(code), set()).add(i)
            for group in kits.values():
                self.assertEqual(len(group), 2*r)
                self.assertEqual({p*i % order for i in group}, group)

    def test_fields(self):
        for p, r in [(2, 1), (3, 1), (2, 2), (5, 1), (7, 1),
                     (2, 3), (3, 2), (2, 4)]:
            with self.subTest(p=p, r=r):
                field = SmallField(p, r)
                q = field.q
                x, y = field.controls()
                z = inverse(mul(x, y))
                count = q*q
                outputs = list(scans(x, y, z, count))
                answers, missing = field.trace_answers()
                for row, a in zip(outputs, answers, strict=True):
                    self.assertEqual(row, tuple(field.add(i, a) for i in field.points))
                group = set(outputs)
                self.assertEqual(len(group), q)
                self.assertEqual({mul(a, b) for a, b in product(group, repeat=2)}, group)
                self.assertEqual(outputs[0], outputs[-1])
                # All bases reset here, and all adjacent pairs except one occur.
                for row in (x, y, z):
                    self.assertEqual(list(scans(row, outputs[0], outputs[0],
                                                count))[-1], outputs[0])
                actual = [row[0] for row in outputs]
                pairs = set(zip(actual, actual[1:]))
                self.assertEqual(pairs, set(product(set(actual), repeat=2))
                                 - {(missing, missing)})
                self.assertEqual(len(pairs), count-1)
                # The two displayed controls are affine, so tracking the images
                # of 0 and 1 suffices to count their whole generated subgroup.
                orbit = [(0, 1)]
                seen = set(orbit)
                for i, j in orbit:
                    for move in (x, y):
                        pair = move[i], move[j]
                        if pair not in seen:
                            orbit.append(pair)
                            seen.add(pair)
                self.assertEqual(len(seen), count*(count-1))

    def test_arbitrary_triples(self):
        # S3 has exponent six. The bases need not satisfy XYZ=1.
        for x, y, z in product(permutations(range(3)), repeat=3):
            ix, iz = inverse(x), inverse(z)
            d = mul(x, iz, ix, z)
            seq = list(scans(x, y, z, 8))
            for a, b, c in zip(seq, seq[1:], seq[2:]):
                self.assertEqual(c, mul(x, b, ix, d, iz, x, inverse(a), ix, b, z))
            period = next(i for i in range(1, 7) if seq[i:i+2] == seq[:2])
            self.assertEqual(seq[period:], seq[:-period])
            self.assertEqual(period, len(set(zip(seq, seq[1:]))))

    def test_larger_host(self):
        # Include two independent cyclic counters of orders 30 and 5. Neither
        # counter changes the observed answer. They enlarge the generated group.
        x, y = SmallField(2, 2).controls()
        a = tuple(range(16, 46))
        b = tuple(range(46, 51))
        x = x+a[1:]+a[:1]+b
        y = y+a+b[1:]+b[:1]
        slots = tuple(range(51))
        words = [slots]
        host = set(words)
        for g in words:
            for op in (x, y):
                h = mul(op, g)
                if h not in host:
                    words.append(h)
                    host.add(h)
        self.assertEqual(len(host), 16*30*5)
        centralizer = [g for g in host if mul(x, g) == mul(g, x)]
        self.assertEqual(len(centralizer), 30*5)
        center = {g for g in centralizer if mul(y, g) == mul(g, y)}
        self.assertEqual(len(center), 10)
        self.assertEqual(center, {g for g in host if g[:16] == slots[:16]})
        answers = list(scans(x, y, inverse(mul(x, y)), 31))
        self.assertTrue(all(g[16:] == slots[16:] for g in answers))
        self.assertEqual(len(set(answers)), 4)
        self.assertEqual(answers[15:], answers[:-15])
        self.assertEqual(len(set(zip(answers, answers[1:]))), 15)

    def test_two_answers(self):
        x, y = (1, 2, 3, 0), (0, 3, 2, 1)
        z = inverse(mul(x, y))
        one, half = tuple(range(4)), mul(x, x)
        self.assertEqual(list(scans(x, y, z, 8)), [one, one, half, half]*2)

    def test_nine_slots(self):
        x = (0, 7, 5, 4, 2, 6, 8, 3, 1)
        y = (3, 6, 0, 5, 8, 2, 4, 7, 1)
        readings = list(scans(x, y, inverse(mul(x, y)), 17))
        self.assertEqual([row[0] for row in readings[:9]], [0, 0, 7, 0, 5, 5, 7, 5, 0])
        self.assertEqual(readings[8:], readings[:-8])
        self.assertEqual(len(set(zip(readings, readings[1:]))), 8)
        self.assertEqual({mul(a, b) for a, b in product(readings, repeat=2)},
                         set(readings))


if __name__ == "__main__":
    unittest.main()
