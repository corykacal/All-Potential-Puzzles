"""Tests for flat_disc_stops.py. Run with python -B lab/test_flat_disc_stops.py."""

import os
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import flat_disc_stops as fds  # noqa: E402


class Numbers(unittest.TestCase):
    def test_root_two(self):
        w = fds.EIGHT.root(8)
        root2 = w + w.conj()
        self.assertEqual(root2 * root2, fds.EIGHT(2))
        self.assertEqual((root2 - F(7, 5)).sign(), 1)
        self.assertEqual((root2 - F(3, 2)).sign(), -1)

    def test_division(self):
        z = fds.GAUSS(2, 1) / fds.GAUSS(1, 2)
        self.assertEqual(z, fds.GAUSS(F(4, 5), F(-3, 5)))
        self.assertEqual(z.norm(), fds.GAUSS(1))

    def test_units(self):
        self.assertIn("all roots of unity", fds.check_units())


class Stops(unittest.TestCase):
    def test_bent_row(self):
        L = fds.bent_row()
        t = fds.GAUSS(F(-3, 5), F(4, 5))
        self.assertEqual(L.stops(1), {fds.GAUSS(1): {0, 2}, t: {0}, t.conj(): {2}})
        self.assertEqual(len(L.stops(0)), 1)
        self.assertEqual(L.mobile(), [(1, 2)])
        self.assertFalse(L.clean())

    def test_straight_row_is_clean(self):
        L = fds.straight_row()
        self.assertTrue(L.clean())
        self.assertEqual([L.order(i) for i in range(4)], [1, 2, 2, 1])

    def test_wheels(self):
        fds.check_wheels(9)

    def test_lattice_bound(self):
        spots = [(x, y) for x in range(-2, 3) for y in range(-2, 3)]
        center = spots.index((0, 0))
        for r, good in ((F(11, 10), True), (F(28, 25), False)):       # half of root 5 is about 1.118
            L = fds.Layout(fds.GAUSS, [(p, r) for p in spots])
            self.assertEqual(all(len(free) == len(L.near[center]) for free in L.stops(center).values()), good)

    def test_triangle(self):
        fds.check_triangle(72)

    def test_three_discs(self):
        fds.check_three(3, (F(6, 5), F(5, 2)), 24)


class Positions(unittest.TestCase):
    def numbers(self, L):
        r = fds.report(L)
        return r["pieces"], r["positions"], r["moves"], r["arrangements"], r["regular_arrangements"]

    def test_counts(self):
        self.assertEqual(self.numbers(fds.equilateral()), (6, 192, 324, 12, 1))
        self.assertEqual(self.numbers(fds.bent_row()), (7, 24, 36, 3, 1))
        self.assertEqual(self.numbers(fds.rhombus()), (8, 540, 1152, 12, 1))
        self.assertEqual(self.numbers(fds.helicopter_rhombus()), (8, 540, 1152, 12, 1))
        self.assertEqual(self.numbers(fds.flat_helicopter()), (11, 720, 2040, 120, 12))

    def test_ring_of_twelve(self):
        L = fds.bent_row()
        machine = fds.Machine(L)
        order, edges = machine.explore()
        both = {k for k, s in enumerate(order) if machine.open(s, 1) and machine.open(s, 2)}
        self.assertEqual(len(both), 12)
        near = {k: {b for a, b, _, _ in edges if a == k and b in both} for k in both}
        self.assertTrue(all(len(x) == 2 for x in near.values()))

    def test_four_turns(self):
        L = fds.bent_row()
        machine = fds.Machine(L)
        a, b = L.turn(1, 0, 2), L.turn(2, 3, 1)
        state, one = machine.start, fds.GAUSS(1)
        for i, t in ((1, a), (2, b), (1, one), (2, one)):
            self.assertTrue(machine.open(state, i))
            state = machine.turn_to(state, i, t)
        self.assertEqual([n for n, _ in machine.arrangement(state)], [2, 0, 1])

    def test_direct(self):
        fds.check_direct(2, 4, 1, 48)

    def test_random_loose(self):
        fds.check_loose(40, 1)


if __name__ == "__main__":
    unittest.main()
