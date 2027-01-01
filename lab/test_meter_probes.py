"""Compare value-only inference to explicit weighted bills and a triangle gate."""
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, log2
from random import Random
import unittest

if __package__:
    from .convex_words import Gate
    from .meter_probes import hidden_corner, recover
else:
    from convex_words import Gate
    from meter_probes import hidden_corner, recover


def bill(pt, t):
    return t*pt[0]+(1-t)*pt[1]


def explicit(points):
    """Partition the interval at every pairwise crossing before minimization."""
    cuts = {Q(0), Q(1)}
    for (a, b), (c, d) in combinations(points, 2):
        diff = a-b-c+d
        if diff:
            t = Q(d-b, diff)
            if 0 < t < 1:
                cuts.add(t)
    xs = sorted(cuts)
    active = {}
    for a, b in zip(xs, xs[1:]):
        pt = min(points, key=lambda q: bill(q, (a+b)/2))
        active[pt] = active.get(pt, 0)+b-a
    return tuple(active), min(active.values())


class ScalarReadingTests(unittest.TestCase):
    def test_hidden_corner(self):
        for j in range(17):
            t = Q(j, 16)
            self.assertEqual(hidden_corner(16, t), hidden_corner(32, t))
        self.assertEqual([hidden_corner(r, Q(1, 32)) for r in (16, 32)], [6, 7])
        for r in (16, 32):
            for t in [Q(0), Q(1, 32), Q(1, 16), Q(1)]:
                gate = Gate([[(1, 0), (1, 1), (0, 1)]], [(1+r*t, 2)], [1])
                self.assertEqual(gate.solve((1,))['costs'][0], hidden_corner(r, t))
        for r in (16, 32, Q(53, 2), 10**19):
            self.assertEqual(recover(lambda t: hidden_corner(r, t)), ((5+2*r, 5), (7, 7)))

    def test_oracle_only(self):
        rng = Random(2537)
        for _ in range(160):
            points = [(rng.randrange(1, 51), rng.randrange(1, 51))
                      for _ in range(rng.randrange(1, 14))]
            target, width = explicit(points)
            queries = set()

            def read(t):
                self.assertNotIn(t, queries)
                queries.add(t)
                return min(bill(x, t) for x in points)

            self.assertEqual(recover(read), target)
            n = len(target)
            level = ceil(log2(2/width))
            self.assertLessEqual(len(queries), 3+2*level*(n-1)+n*(n-1)//2)

    def test_refuse_unverified_result(self):
        with self.assertRaises(ValueError):
            recover(lambda t: t*t, max_depth=2)
        with self.assertRaises(ValueError):
            recover(lambda t: t*(1-t), max_depth=4)
        with self.assertRaises(ValueError):
            recover(lambda t: hidden_corner(2**20, t), max_depth=4)


if __name__ == '__main__':
    unittest.main()
