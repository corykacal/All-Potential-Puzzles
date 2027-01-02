#!/usr/bin/env python3
"""Tests for whole_turn_axes.py. Run: python -B lab/test_whole_turn_axes.py"""
import os
import random
import sys
import unittest
from fractions import Fraction as F
from itertools import combinations, product

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import whole_turn_axes as W

CUBE = W.solids()["cube"]
COARSE = [W.GRID[k] for k in range(0, len(W.GRID), 4)] + [F(7, 8)]


def both(lines, hs):
    return [(e, h) for v, h in zip(lines, hs) for e in (v, W.neg(v))]


class Numbers(unittest.TestCase):
    def test_signs(self):
        rnd = random.Random(1)
        for _ in range(2000):
            p, q = F(rnd.randint(-30, 30), 7), F(rnd.randint(-30, 30), 11)
            x = W.N(p, q, 5)
            self.assertEqual(x.sign(), (float(x) > 1e-12) - (float(x) < -1e-12))
            a, b = W.N(rnd.randint(-9, 9), rnd.randint(-9, 9), 5), W.N(rnd.randint(-9, 9), 1, 5)
            m = W.N(rnd.randint(9, 20), rnd.randint(-3, 3), 5)
            f = float(a) + float(b) * float(m) ** .5
            self.assertEqual(W.sign_root(a, b, m), (f > 1e-9) - (f < -1e-9))

    def test_crossing(self):
        rnd = random.Random(2)
        from math import acos, degrees
        for _ in range(3000):
            a, b = (W.vec(*[rnd.randint(-4, 4) for _ in range(3)]) for _ in range(2))
            if all(x == 0 for x in a) or all(x == 0 for x in b) or W.parallel(a, b):
                continue
            h, k = F(rnd.randint(0, 19), 20), F(rnd.randint(0, 19), 20)
            d, e, r = degrees(acos(h)), degrees(acos(k)), W.angle(a, b)
            if min(abs(r - d - e), abs(r - abs(d - e))) < 1e-6:
                continue
            self.assertEqual(W.crosses(a, h, b, k), abs(d - e) < r < d + e)
            self.assertEqual(W.nested(a, h, b, k), r < abs(d - e))


class TheList(unittest.TestCase):
    def test_first_uneven_shells(self):
        want = {
            "tetrahedron": {("edge", "edge"): 90.0},
            "cube": {("corner", "edge"): 90.0, ("edge", "corner"): 90.0, ("edge", "edge"): 60.0},
            "dodecahedron": {("face", "edge"): 90.0, ("edge", "face"): 90.0, ("corner", "corner"): 70.53,
                             ("corner", "edge"): 54.74, ("edge", "corner"): 54.74, ("edge", "edge"): 36.0}}
        for name, orbits in W.solids().items():
            got = {k: bad for k, (_, bad) in W.table(orbits).items() if bad}
            self.assertEqual(got, want[name])

    def test_rule_on_a_grid(self):
        for name, orbits in W.solids().items():
            more = W.same_corners if name == "tetrahedron" else lambda hs: False
            counts, odd = W.sweep(orbits, COARSE, more)
            self.assertEqual(odd, [], name)
            self.assertGreater(counts["closed"], 0)
            self.assertGreater(counts["not closed"], 0)
        for m in (2, 3, 4, 6):
            self.assertEqual(W.sweep_prism(m, COARSE)[2], [])

    def test_even_test_is_closed(self):
        for orbits in W.solids().values():
            for hs in product([None, F(1, 2), F(4, 5)], repeat=3):
                cuts = [(v, h) for (_, vs), h in zip(orbits.values(), hs) if h is not None for v in vs]
                for i in range(0, len(cuts), 9):
                    view = W.View(cuts, i)
                    if len(view.near) < 25:
                        self.assertEqual(view.closed(), view.even())

    def test_known_puzzles(self):
        face, corner, edge = (CUBE[k][1] for k in ("face", "corner", "edge"))
        for h in (F(0), F(1, 3), F(3, 5)):
            self.assertTrue(W.closed([(v, h) for v in face]))
            self.assertTrue(W.closed([(v, h) for v in corner]))
        self.assertEqual(set(W.orders([(v, F(0)) for v in face])), {4})
        self.assertEqual(set(W.orders([(v, F(0)) for v in corner])), {3})
        self.assertEqual(set(W.orders([(v, F(1, 3)) for v in corner])), {3})
        self.assertFalse(W.closed([(v, F(17, 20)) for v in edge]))
        self.assertTrue(W.closed([(v, F(7, 8)) for v in edge]))           # the caps do not meet
        twenty = W.solids()["dodecahedron"]["corner"][1]
        self.assertTrue(W.closed([(v, F(9, 10)) for v in twenty]))        # three nearest neighbors
        self.assertFalse(W.closed([(v, F(4, 5)) for v in twenty]))        # the next six as well

    def test_helicopter_stop(self):
        cuts = [(v, F(17, 20)) for v in CUBE["edge"][1]]
        view = W.View(cuts, 0)
        cosines = sorted(round(W.turn_degrees(view.a, t), 2) for t in view.stops() if not view.maps(t))
        self.assertEqual(cosines, [-109.47, -70.53, 70.53, 109.47])


class OtherSystems(unittest.TestCase):
    def test_two_lines(self):
        """Cuts on two lines: closed unless the lines are perpendicular and one line sees cuts of the
        other of which some but not all come in equal opposite pairs."""
        x = W.vec(1, 0, 0)
        for y in (W.vec(0, 1, 0), W.vec(1, 1, 0), W.vec(1, 3, 0), W.vec(-2, 1, 0)):
            for one, two in product(product([None, F(1, 10), F(1, 5)], repeat=2), repeat=2):
                for extra in (None, F(3, 10)):
                    cuts = [(e, h) for v, hs in ((x, one), (y, two)) for e, h in zip((v, W.neg(v)), hs)
                            if h is not None]
                    if extra is not None:
                        cuts.append((x, extra))
                    def mixed(v, other):
                        a = [h for e, h in cuts if W.parallel(e, v) and W.dot(e, v).sign() > 0]
                        b = [h for e, h in cuts if W.parallel(e, v) and W.dot(e, v).sign() < 0]
                        pairs = set(a) & set(b)
                        return bool(pairs) and (set(a) | set(b)) != pairs and any(
                            W.parallel(e, other) for e, _ in cuts)
                    right = W.dot(x, y) == 0
                    want = not (right and (mixed(x, y) or mixed(y, x)))
                    self.assertEqual(W.closed(cuts), want, (y, one, two, extra))

    def test_three_lines(self):
        """Three lines with equal cuts at both ends, all crossing. Every cap has a real whole turn and
        the system is closed exactly for perpendicular lines and for a flat star of equal cuts."""
        vs = [v for v in product((-1, 0, 1), repeat=3) if v > (0, 0, 0)]
        vs += [(1, 2, 0), (1, 1, -2)]
        lines = [W.vec(*v) for v in vs]
        for three in combinations(lines, 3):
            pair = [W.dot(a, b) for a, b in combinations(three, 2)]
            flat = W.dot(three[0], W.cross(three[1], three[2])) == 0
            for hs in ((F(1, 10),) * 3, (F(1, 10), F(1, 10), F(1, 12)), (F(1, 10), F(1, 12), F(1, 14))):
                cuts = both(three, hs)
                live = W.closed(cuts) and min(W.orders(cuts)) > 1
                star = flat and len(set(hs)) == 1 and all(
                    W.distance(a, b)[1] == F(1, 4) for a, b in combinations(three, 2))
                self.assertEqual(live, all(p == 0 for p in pair) or star, (three, hs))

    def test_closed_crossing_systems_are_symmetric(self):
        """When all cuts on different lines cross, a closed system is symmetric as a whole."""
        rays = [W.vec(*v) for v in product((-1, 0, 1), repeat=3) if any(v)]
        rnd, found = random.Random(3), 0
        for _ in range(3000):
            cuts = [(v, F(rnd.choice((1, 1, 1, 2)), 20)) for v in rnd.sample(rays, rnd.randint(2, 7))]
            if W.closed(cuts):
                found += 1
                self.assertTrue(W.symmetric(cuts))
        self.assertGreater(found, 50)

    def test_row_and_network(self):
        cuts = [(v, F(17, 20)) for v in W.row(4)]
        self.assertTrue(W.closed(cuts) and W.no_nesting(cuts) and W.connected(cuts))
        self.assertEqual(W.orders(cuts), [1, 2, 2, 1])
        self.assertFalse(W.symmetric(cuts))
        net = [(v, F(19, 20)) for v in W.network()]
        self.assertTrue(W.closed(net) and W.no_nesting(net) and W.connected(net))
        self.assertEqual(min(W.orders(net)), 2)
        self.assertFalse(W.symmetric(net))

    def test_three_caps(self):
        opens, home, start = W.three_caps()
        self.assertEqual((len(opens), home, opens[start]), (28, [start], [0, 1, 2]))
        cuts = [(W.vec(*v), F(1, 3)) for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
        self.assertFalse(W.closed(cuts))

    def test_double_stop(self):
        cuts, moved = W.double_stop()
        for i in range(4):                       # no single stop but the turn by nothing
            view = W.loose_view(cuts, i)
            self.assertTrue(view.closed())
            self.assertLessEqual(view.order(), 1)
        z, mid, low, target = cuts
        self.assertTrue(W.inside(*z, *mid) and W.inside(*mid, *low) and W.inside(*z, *target))
        self.assertFalse(W.nested(*mid, *target) or W.crosses(*mid, *target))
        self.assertFalse(W.nested(*low, *target) or W.crosses(*low, *target))

    def test_play(self):
        face = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
        corner = list(product((1, -1), repeat=3))
        edge = [v for v in product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 2]
        moments = 0
        for seed in range(3):
            for axes, turns in ((face, [1, -1, 2, -2, 3, -3]), (corner, [1, -1, 2, -2, 5, -5])):
                bad, n = W.play(axes, 3, turns, 40, seed)
                self.assertIsNone(bad)
                moments += n
            self.assertIsNotNone(W.play(edge, 8, [0, 0, 2, -2], 60, seed)[0])
        self.assertGreater(moments, 10)


if __name__ == "__main__":
    unittest.main()
