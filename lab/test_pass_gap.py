"""Check single-pass direct products on permutations, including every product."""

from itertools import product
from math import gcd
import unittest


def projective(p, a, b, c, d):
    def point(x, y):
        return p if y % p == 0 else x * pow(y, -1, p) % p
    return tuple(point(a*i + b, c*i + d) for i in range(p)) + (point(a, c),)


def mul(g, h):
    return tuple(g[i] for i in h)


def powers(g):
    result = [tuple(range(len(g)))]
    while (h := mul(result[-1], g)) != result[0]:
        result.append(h)
    return result


def kit(p, x, z):
    y = projective(p, 1, x-z, 0, 1)
    third = projective(p, 0, -1, 1, z)
    yz = mul(y, third)
    first = tuple(yz.index(i) for i in range(p+1))
    rows = [powers(g) for g in (first, y, third)]
    assert [len(r) for r in rows] == [(p-1)//2, p, (p+1)//2]

    def read(t):
        a, b, c = (r[t % len(r)] for r in rows)
        return mul(a, mul(b, c))
    return read, p * (p*p-1) // 4


def simultaneous(a, b, m, n):
    d = gcd(m, n)
    if (a-b) % d:
        raise ValueError("incompatible addresses")
    return a + m * (((b-a)//d * pow(m//d, -1, n//d)) % (n//d))


class PassGap(unittest.TestCase):
    def verify_pair(self, letters, row, col):
        f, m = kit(*row[:3])
        g, n = kit(*col[:3])
        requests = {}
        for (i, a), (j, b) in product(zip(letters, row[3], strict=True),
                                       zip(letters, col[3], strict=True)):
            t = simultaneous(a, b, m, n)
            self.assertEqual((t % m, t % n), (a, b))
            requests[i, j] = (f(t), g(t))
        self.assertEqual(len(set(requests.values())), len(letters)**2)
        for (left, u), (right, v) in product(requests.items(), repeat=2):
            key = tuple(map(mul, left, right))
            self.assertEqual(tuple(map(mul, u, v)), requests[key])

    def test_two_symmetric_groups(self):
        a, b = (1, 0, 2), (0, 2, 1)
        s = ((0, 1, 2), a, b, mul(a, b), mul(b, a), mul(mul(a, b), a))
        self.verify_pair(s, (37, 4, 3, (0, 8412, 4194, 4218, 8436, 12630)),
                         (97, 15, 3, (0, 114072, 89082, 201822, 129174, 15102)))
        with self.assertRaises(ValueError):
            simultaneous(0, 1, 12654, 228144)

    def test_two_fours(self):
        self.verify_pair(powers((1, 2, 3, 0)),
                         (97, 15, 3, (0, 57036, 114072, 171108)),
                         (137, 8, 3, (0, 179364, 332832, 150804)))

    def test_quaternion_on_48_slots(self):
        def linear(a, b, c, d):
            return tuple(7*((a*u + b*v) % 7) + (c*u + d*v) % 7 - 1
                         for u, v in product(range(7), repeat=2) if u or v)
        x, y, z = map(powers, (linear(3, 7, -1, -2), linear(1, -2, 0, 1),
                               linear(0, -1, 1, 3)))

        def read(t):
            return mul(x[t % len(x)], mul(y[t % len(y)], z[t % len(z)]))
        identity, minus = read(0), linear(-1, 0, 0, -1)
        group = {read(t+j) for t in (0, 32, 43, 74) for j in (0, 84)}
        self.assertEqual(read(1), identity)
        self.assertEqual(read(84), minus)
        self.assertEqual(len(group), 8)
        self.assertEqual({mul(g, h) for g in group for h in group}, group)
        self.assertEqual({mul(g, g) for g in group - {identity, minus}}, {minus})
        self.assertNotEqual(mul(read(32), read(43)), mul(read(43), read(32)))

    def test_no_two_whole_cosets_at_one_point(self):
        for p in (5, 7, 11, 13, 17, 19):
            n = (p-1)//2

            def trace(order):
                return next(z for z in range(p)
                            if len(powers(projective(p, 0, -1, 1, z))) == order)
            read, period = kit(p, trace(n), trace(n+1))
            hits = {read(i) for i in range(period)}
            translations = [projective(p, 1, k, 0, 1) for k in range(p)]
            for point in range(p+1):
                a = projective(p, 1, 0, 0, 1) if point == p else projective(p, point, -1, 1, 0)
                inv = tuple(a.index(i) for i in range(p+1))
                affine = {mul(inv, mul(h, a)) for h in hits if h[point] == point}
                self.assertLessEqual(sum(all(mul(h, u) in affine for u in translations)
                                         for h in affine), p)


if __name__ == "__main__":
    unittest.main()
