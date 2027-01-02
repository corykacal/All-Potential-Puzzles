#!/usr/bin/env python3
"""Tests for riding_pieces.py.  The rules are written out again here and not taken from the constructors."""
import random
import unittest
from itertools import combinations, product

import riding_pieces as r


def exact(k, hidden, legal, allowed=any):
    """Exactness from a plain predicate legal(switches, hidden places), by union of neighbouring poses."""
    poses = {(s, y) for s in product((0, 1), repeat=k) for y in product(*map(range, hidden)) if legal(s, y)}
    root = {p: p for p in poses}

    def find(p):
        while root[p] != p:
            root[p] = p = root[root[p]]
        return p

    for s, y in poses:
        for i in range(len(y)):
            q = s, y[:i] + (y[i] + 1,) + y[i + 1:]
            if q in poses:
                root[find(q)] = find((s, y))
    settings = [s for s in product((0, 1), repeat=k) if allowed(s)]
    if {s for s, _ in poses} != set(settings) or len({(p[0], find(p)) for p in poses}) != len(settings):
        return False
    flips = {(s, j) for s, y in poses for j in range(k) if (s[:j] + (1 - s[j],) + s[j + 1:], y) in poses}
    return all((s, j) in flips for s in settings for j in range(k) if allowed(s[:j] + (1 - s[j],) + s[j + 1:]))


def same(machine, legal):
    k = machine.k
    return all(machine.legal(s + y) == bool(legal(s, y)) for s in product((0, 1), repeat=k)
               for y in product(*map(range, machine.places)))


class Riding(unittest.TestCase):
    def test_three(self):
        legal = lambda s, y: s[1] or (s[2] if y[0] else s[0])
        self.assertTrue(exact(3, [2], legal))
        self.assertTrue(same(r.three(), legal))

    def test_five_by_hand(self):
        """Counters A and B at P, E, N.  The puzzle of the note."""
        def legal(s, y):
            a, b = y
            return ((s[3] or (a == 1 or s[2] and a == 0 or s[0] and a == 2))
                    and (s[4] or (b == 1 or s[2] and b == 0 or s[1] and b == 2))
                    and (s[3] or s[4] or not a == b == 1))
        self.assertTrue(exact(5, [3, 3], legal))
        self.assertTrue(same(r.teams(5), legal))

    def test_four_by_hand(self):
        def legal(s, y):
            return ((s[2] or not y[0] or s[0]) and (s[3] or not y[1] or s[1]) and (s[2] or s[3] or y[0] or y[1]))
        self.assertTrue(exact(4, [2, 2], legal))
        self.assertTrue(same(r.teams(4), legal))

    def test_teams(self):
        for k in range(4, 10):
            for lift in (True, False):
                machine = r.teams(k, lift)
                self.assertEqual(len(machine.places), -(-2 * k // 5))
                self.assertLessEqual(max(machine.places), 6)
                if k < 9 or lift:
                    self.assertEqual(r.faults(machine, any), [], (k, lift))

    def test_hands(self):
        for k in range(1, 6):
            legal = lambda s, y: s[y[2]] if y[0] else s[y[1]]
            self.assertTrue(exact(k, [2, k, k], legal))
            self.assertTrue(same(r.hands(k), legal))
            self.assertEqual(r.faults(r.hands(k, True), any), [])

    def test_plate(self):
        rows = "111", "243", "223"
        legal = lambda s, y: s[4] or s[int(rows[y[0]][y[1]]) - 1]
        self.assertTrue(exact(5, [3, 3], legal))
        self.assertEqual(r.faults(r.plate(), any), [])
        self.assertEqual(r.faults(r.plate(False), any), [])

    def test_broken_machines_are_found(self):
        self.assertFalse(exact(3, [2], lambda s, y: s[1] or s[0]))
        self.assertFalse(exact(3, [3], lambda s, y: s[y[0]]))           # one selector cannot pass its middle place
        broken = r.hands(3)
        broken.pairs.popitem()
        self.assertTrue(r.faults(broken, any))

    def test_one_rider(self):
        self.assertFalse(r.one_rider(3, 1, False))
        found = r.one_rider(3, 2, False, first=False)
        self.assertTrue(found)
        for rows in found:                                              # each one is exact by the plain test
            legal = lambda s, y: rows[y[0] + 2 * s[0]] and s[1:] in rows[y[0] + 2 * s[0]]
            self.assertTrue(exact(3, [2], legal))
        for n in (1, 2, 3):
            self.assertFalse(r.one_rider(3, n, True))
        for n in (1, 2):
            self.assertFalse(r.one_rider(4, n, False))

    def test_loops(self):
        for machine in [r.three(), r.plate(), r.plate(False)] + [r.teams(k) for k in (4, 5)] + [
                r.hands(k) for k in (3, 4)]:
            self.assertEqual(r.betti(machine.poses()), [1])
        for machine in (r.three(), r.teams(4), r.teams(5), r.hands(3)):
            self.assertEqual(len(r.collapse(machine.poses())), 1)
        # the same number of pieces without lifting keeps one loop, as the pieces on rails do
        self.assertEqual(r.betti(r.teams(5, lift=False).poses()), [1, 1])

    def test_clauses(self):
        rng = random.Random(7)
        for _ in range(60):
            n = rng.choice((3, 4, 5))
            clauses = [tuple((i, rng.randrange(2)) for i in rng.sample(range(n), rng.choice((2, 3, 3))))
                       for _ in range(rng.randint(1, 4))]
            allowed = lambda s: all(any(s[i] == v for i, v in c) for c in clauses)
            machine = r.clause_riders(n, clauses)
            self.assertEqual(len(machine.places), sum(len(c) == 3 for c in clauses))
            self.assertEqual(r.faults(machine, allowed), [], clauses)
            settings = [s for s in product((0, 1), repeat=n) if allowed(s)]
            if settings:
                self.assertEqual(r.betti(machine.poses()), r.betti(settings), clauses)

    def test_solids(self):
        names = ["1", "2", "3", "rider"]
        count, least, whole = r.test_solids(r.three(), r.solids(), names, r.rest_state)
        self.assertEqual((count, least, whole), (12, 1, True))
        self.assertTrue(all(map(r.joined, r.solids().values())))
        names = [("x", j) for j in range(3)] + [("h", h) for h in range(3)]
        count, least, whole = r.test_solids(r.hands(3, True), r.hand_solids(3), names, lambda p: r.hand_state(3, p))
        self.assertEqual((count, whole), (120, True))
        self.assertGreaterEqual(least, 1)
        self.assertTrue(all(map(r.joined, r.hand_solids(3).values())))

    def test_assembly(self):
        self.assertTrue(r.assembled())
        for k in (2, 3, 5):
            self.assertTrue(r.assembled(k))

    def test_ranks(self):
        ring = {p for p in product(range(3), repeat=2) if p != (1, 1)}
        self.assertEqual(r.betti(ring), [1, 1])
        self.assertEqual(r.betti({p for p in product(range(3), repeat=3) if p != (1, 1, 1)}), [1, 0, 1])


if __name__ == "__main__":
    unittest.main()
