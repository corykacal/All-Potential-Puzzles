"""Exact tests of the closed triangle of plates."""
import random
import unittest
from fractions import Fraction
from itertools import product

if __package__:
    from . import crossbar_triangle as ct
else:
    import crossbar_triangle as ct


class TriangleTests(unittest.TestCase):
    def test_random_tables(self):
        rng = random.Random(7)
        for n, m in [(1, 1), (2, 1), (3, 1), (4, 1), (2, 2), (3, 2)]:
            for density in (0, .15, .4):
                t = ct.Triangle(n, m, rng.randrange(1, 3), ct.random_tables(n, m, density, rng))
                ct.check(t, 64, rng)

    def test_every_table_with_two_stops(self):
        cells = list(product(range(2), repeat=2))
        tables = [{c for k, c in enumerate(cells) if mask >> k & 1} for mask in range(16)]
        for three in random.Random(2).sample(list(product(range(16), repeat=3)), 150):
            t = ct.Triangle(2, 1, 1, {(F, 0, 0): tables[three[F]] for F in range(3)})
            parts = {p: t.plate(*p) for p in t.names()}
            for stop in ct.positions(t, 8, None):
                self.assertEqual(ct.fits(t, parts, stop), t.good(stop))

    def test_a_missing_or_extra_stud_is_noticed(self):
        t = ct.Triangle(3, 1, 1, {(0, 0, 0): {(1, 1)}})
        parts = {p: t.plate(*p) for p in t.names()}
        t.bad = {}
        self.assertFalse(all(ct.fits(t, parts, s) == t.good(s) for s in ct.positions(t, 27, None)))
        parts = {p: t.plate(*p) for p in t.names()}
        t.bad = {(2, 0, 0): {(2, 0)}}
        self.assertFalse(all(ct.fits(t, parts, s) == t.good(s) for s in ct.positions(t, 27, None)))

    def test_inside_the_cube(self):
        for n, m, g in [(1, 1, 1), (4, 1, 2), (2, 3, 1)]:
            t = ct.Triangle(n, m, g)
            self.assertEqual(t.size(), 2*m*(n+3) + 2*n + 5 + g)
            for F, i in t.names():
                for stop in (0, n-1):
                    for low, high in ct.moved(t.plate(F, i), t.along(F, stop)):
                        self.assertTrue(all(-t.D <= x for x in low))
                        self.assertTrue(all(x <= -t.D + t.size() for x in high))

    def test_snug(self):
        t = ct.Triangle(7, 1, 1, ct.snug_tables())
        self.assertEqual(ct.solve(t, (6, 6, 6), (0, 0, 0)), 42)
        route = [tuple(int(d) for d in stop) for stop in ct.SNUG_ROUTE.split()]
        self.assertEqual(len(route), 22)
        parts = {p: t.plate(*p) for p in t.names()}
        for p, q in zip(route, route[1:]):
            for place in (tuple(2*x for x in p), tuple(x+y for x, y in zip(p, q))):
                self.assertTrue(ct.fits(t, parts, dict(zip(t.names(), place))))

    def test_depth_of_one_piece_plates(self):
        # only the stops 0 and 0 are allowed: every finger sits in a pocket
        t = ct.Triangle(2, 1, 1, {(F, 0, 0): {(0, 1), (1, 0), (1, 1)} for F in range(3)})
        home = {p: 0 for p in t.names()}
        for alpha in (Fraction(3, 5), Fraction(3, 4), Fraction(9, 10)):
            g = 1 - alpha
            self.assertTrue(ct.apart_in_one_piece(t, alpha, 2*g, home))
            self.assertFalse(ct.apart_in_one_piece(t, alpha, 2*g + Fraction(1, 100), home))
            small = ct.Triangle(1)
            home1 = {p: 0 for p in small.names()}
            self.assertTrue(ct.free_plates_part(small, alpha, 2*g, home1, 1))
            self.assertFalse(ct.free_plates_part(small, alpha, 2*g + Fraction(1, 100), home1, 1))

    def test_one_piece_for_random_tables(self):
        rng = random.Random(4)
        for n in (2, 3):
            t = ct.Triangle(n, 1, 1, ct.random_tables(n, 1, .3, rng))
            for stop in ct.positions(t, 27, rng):
                if t.good(stop):
                    self.assertTrue(ct.apart_in_one_piece(t, Fraction(3, 4), Fraction(1, 2), stop))

    def test_gap_of_a_quarter(self):
        self.assertTrue(ct.split_reading(Fraction(1, 4)))
        self.assertFalse(ct.split_reading(Fraction(249, 1000)))

    def test_rule_sets(self):
        cells = list(product(range(2), repeat=2))
        tables = [[c for k, c in enumerate(cells) if mask >> k & 1] for mask in range(16)]
        ring, rows = set(), set()
        for p, q, r in product(tables, repeat=3):
            legal = frozenset((a, b, c) for a, b, c in product(range(2), repeat=3)
                              if (a, b) in p and (b, c) in q and (c, a) in r)
            ring.add(legal)
            if 15 in map(tables.index, (p, q, r)):
                rows.add(legal)
        self.assertEqual((len(ring), len(rows)), (166, 158))
        # the eight others: each two of the three plates may not both be at their marked stop
        marked = {frozenset(x for x in product(range(2), repeat=3)
                            if sum(a == b for a, b in zip(x, mark)) <= 1)
                  for mark in product(range(2), repeat=3)}
        self.assertEqual(ring - rows, marked)


if __name__ == "__main__":
    unittest.main()
