"""Exact finite checks for research/universal/universal_sublevels.md, with no file output.

Coordinates are in eighths, prices of controls are doubled, costs are in
sixteenths. Consecutive input poses lie in a common half and face. Their
linear join therefore gives a legal path, including pauses at endpoints.
"""
from collections import Counter
from itertools import pairwise, product
import unittest


ONE = 8
PRICES = (2, 3, 2, 3, 4)
ZERO = (0,) * 5


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def legal(z):
    return min(z) >= 0 and not (z[0]*z[2] or z[1]*z[3])


def weight(q, unit=ONE):
    return 2*min(q, unit-q)


def compatible(a, b):
    return (a[0]-4)*(b[0]-4) >= 0 and legal(add(a[1], b[1]))


def variation(path):
    return tuple(sum(abs(x-y) for x, y in pairwise(row)) for row in zip(*path))


def cost(q, z, prices=PRICES):
    return 2*sum(abs(x-y) for x, y in pairwise(q)) + dot(prices, variation(z))


def compress(z):
    """Use the original samples directly, without choosing middle crossings."""
    w = list(map(sum, z))
    left = [ONE-max(w[:i+1]) for i in range(len(z))]
    right = [ONE-max(w[i:]) for i in range(len(z))]
    y = tuple(min(x+l+r for x, l, r in zip(row, left, right)) for row in zip(*z))
    v = []
    for i in range(len(z)):
        row = []
        for j, peak in enumerate(y):
            a = min(peak, min(p[j]+r for p, r in zip(z[i:], right[i:])))
            b = min(peak, min(p[j]+l for p, l in zip(z[:i+1], left[:i+1])))
            row.append(a+b-peak)
        v.append(tuple(row))
    return y, v, [ONE-l-r for l, r in zip(left, right)]


class UniversalSublevelsTest(unittest.TestCase):
    def check_stages(self, q, z, y, v, tau, cone):
        m = sum(y)
        if cone:
            r = add(y, (0, 0, 0, 0, ONE-m))
            # m and tau are multiples of 4 on this grid.
            h = [add(row, (0, 0, 0, 0, (ONE-m)*t//ONE)) for row, t in zip(v, tau)]
        else:
            self.assertIn(m, (4, 8))
            r = tuple(ONE*x//m for x in y)
            h = [tuple(ONE*x//m for x in row) for row in v]

        self.assertTrue(legal(r) and sum(r) == ONE)
        weights = list(map(sum, h))
        self.assertTrue(all(w % 2 == 0 for w in weights))
        u = [w//2 if old <= 4 else ONE-w//2 for old, w in zip(q, weights)]
        self.assertEqual(u, sorted(u))
        self.assertEqual([weight(x) for x in u], weights)
        self.assertEqual(variation(h), add(r, r))
        optimum = 2*ONE + 2*dot(PRICES, r)
        self.assertEqual(cost(u, h), optimum)
        self.assertLessEqual(optimum, cost(q, z))

        # Convex first stage. Check common halves, allowed unions and midpoint.
        for a, b, x, t in zip(q, u, z, h):
            self.assertTrue(compatible((a, x), (b, t)))
            self.assertTrue(legal(add(t, r)))
            self.assertEqual(sum(add(x, t)), weight(a+b, 2*ONE))
        twice_mid = [add(x, t) for x, t in zip(z, h)]
        self.assertLessEqual(cost(add(q, u), twice_mid), 2*cost(q, z))

        # Second stage at fixed progress. Each component rises, then falls.
        target = [tuple(x*w//ONE for x in r) for w in weights]
        self.assertEqual(variation(target), add(r, r))
        self.assertEqual(variation([add(s, t) for s, t in zip(h, target)]),
                         tuple(4*x for x in r))

        # A clock interpolation can cross the middle between sample times.
        # Insert that peak explicitly and keep both coordinates doubled.
        progress = sorted([x+2*i for i, x in enumerate(u)] + [ONE])
        moving = [tuple(x*weight(t, 2*ONE)//ONE for x in r) for t in progress]
        self.assertEqual(cost(progress, moving), 2*optimum)
        if q == [0, 2, 4, 6, 8] and all(
                tuple(ONE*x for x in row) == tuple(weight(t)*y for y in z[2])
                for t, row in zip(q, z)):
            self.assertEqual((u, h, target), (q, z, z))

    def test_square_census(self):
        grid = [(q, z) for q in range(0, ONE+1, 2) for z in product((0, 4, 8), repeat=5)
                if sum(z) == weight(q) and legal(z)]
        self.assertEqual(len(grid), 25)
        counts = Counter()
        for middle in product(grid, repeat=3):
            path = [(0, ZERO), *middle, (ONE, ZERO)]
            if not all(compatible(a, b) for a, b in pairwise(path)):
                continue
            q, z = map(list, zip(*path))
            y, v, tau = compress(z)
            m, var = sum(y), variation(z)
            total = sum(var)
            self.assertTrue(0 <= m <= ONE)
            self.assertGreaterEqual(total + 2*m, 4*ONE)
            # Weighted control travel in sixteenths, i.e. 32 times K.
            first = 2*dot(PRICES, y) + 2*total - 4*m
            self.assertGreaterEqual(dot(PRICES, var), first)
            self.assertGreaterEqual(first, 2*dot(PRICES, y) + 8*(ONE-m))
            self.assertEqual(variation(v), add(y, y))
            for old, new in zip(z, v):
                self.assertTrue(all(0 <= x <= b for x, b in zip(new, old)))
                if sum(old) == ONE:
                    self.assertEqual(new, y)
            self.check_stages(q, z, y, v, tau, True)
            if cost(q, z) < 5*16:
                counts["below"] += 1
                counts["bare_square"] += all(x[-1] == 0 for x in z)
                self.check_stages(q, z, y, v, tau, False)
            counts["all"] += 1
            counts["reverse"] += any(x > t for x, t in pairwise(q))
            counts["zero"] += m == 0
            counts["sharp"] += total + 2*m == 4*ONE
        self.assertEqual(counts, dict(all=4325, reverse=1454, zero=2234,
                                      sharp=2305, below=400, bare_square=296))

    def test_unique_cheapest(self):
        grid = [(q, (x, weight(q)-x)) for q in range(0, ONE+1, 2)
                for x in range(0, weight(q)+1, 4)]
        # Price scales here are 2*p for progress and 4*g for the gap.
        prices = list(product((1, 2, 8), repeat=2))
        attained = set()
        paths = checks = 0
        for middle in product(grid, repeat=4):
            q, z = zip((0, (0, 0)), *middle, (ONE, (0, 0)))
            if any(min(a, b) < 4 < max(a, b) for a, b in pairwise(q)):
                continue
            paths += 1
            y, _, tau = compress(z)
            h = sum(abs(a-b) for a, b in pairwise(q)) - ONE
            var, missing = variation(z), ONE-sum(y)
            self.assertTrue(all(sum(pose)+h >= t for pose, t in zip(z, tau)))
            self.assertGreaterEqual(var[1]-2*y[1]+2*h, 2*missing)
            for p, gap in prices:
                c = (4, 4+gap)
                threshold = 8 + min(gap, p)
                # Multiply the sharper inequality by 64.
                left = 2*p*h + dot(c, var)
                right = 2*(dot(c, y) + threshold*missing)
                self.assertGreaterEqual(left, right)
                if missing == ONE and left == right:
                    attained.add((p, gap))
                checks += 1
        self.assertEqual((paths, checks), (1620, 14580))
        self.assertEqual(attained, set(prices))

    def test_cheap_edge_boundary(self):
        q = (0, 4, 4, 8)
        for m in range(ONE+1):
            z = [(0, 0, 0), (ONE, 0, 0), (m, ONE-m, 0), (0, 0, 0)]
            y, _, _ = compress(z)
            self.assertEqual(y, (m, 0, 0))
            self.assertEqual(cost(q, z, (2, 2, 4)), 5*16 - 4*m)
            self.assertEqual(cost(q, z, (2, 2, 4)), 2*ONE + 2*dot((2, 2, 4), (m, 0, ONE-m)))
        # At m=0 normalization fails, and a star at 5/2 would overspend.
        self.assertEqual(2*ONE + 2*dot((2, 2, 5), (0, 0, ONE)), 6*16)


if __name__ == "__main__":
    unittest.main()
