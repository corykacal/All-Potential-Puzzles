"""Checks for three_copies.py. The loops are counted by flooding all states, without the proof."""

import random
import unittest

from three_copies import (Circuit, Play, count_loops, dimacs, holds, long_rules, machine_moves, puzzle_moves,
                          rules)


def random_circuit(rng, n, g):
    gates = [(rng.randrange(n + k), rng.randrange(n + k)) for k in range(g)]
    return Circuit(n, gates, n + g - 1)


def settings(n):
    return [[bool(i >> v & 1) for v in range(n)] for i in range(1 << n)]


class Machine(unittest.TestCase):
    def test_numbers(self):
        rng = random.Random(1)
        for n, g in [(1, 1), (2, 3), (3, 5), (4, 9), (5, 20)]:
            c = random_circuit(rng, n, g)
            out = rules(c)
            pieces = {a for r in out for a, _ in r}
            self.assertEqual(len(long_rules(c)), 60 * n + 36 * g + 25)
            self.assertEqual(len(out), 84 * n + 48 * g + 25)
            self.assertEqual(len(pieces), n + 48 * n + 24 * g + 15)
            self.assertEqual(sorted({len(r) for r in out}), [2, 3])
            self.assertEqual(sum(len(r) == 3 for r in out), 84 * n + 48 * g + 13)
            for r in out:
                self.assertFalse(any((a, 1 - b) in r for a, b in r))
            self.assertTrue(dimacs(c).startswith("p cnf %d %d" % (49 * n + 24 * g + 15, 84 * n + 48 * g + 25)))

    def test_play(self):
        """Every legal flip can be played from random hidden states, and only legal settings are shown."""
        rng = random.Random(2)
        played = 0
        for n, g in [(2, 3), (3, 4), (3, 6), (4, 7)]:
            for _ in range(3):
                c = random_circuit(rng, n, g)
                legal = [x for x in settings(n) if c.accepts(x)]
                if not legal:
                    continue
                play = Play(c, rng.choice(legal))
                names = [a for a in play.state if a[0] != "x"]
                for _ in range(6):
                    for _ in range(400):
                        a = rng.choice(names)
                        if play.can(a):
                            play.push(a)
                    self.assertTrue(all(holds(r, play.state) for r in play.rules))
                    x = play.reading()
                    self.assertTrue(c.accepts(x))
                    for v in range(n):
                        y = [b ^ (i == v) for i, b in enumerate(x)]
                        if not c.accepts(y):
                            self.assertFalse(play.can(("x", v)))
                            continue
                        before = play.visible
                        play.flip(v)
                        self.assertEqual(play.reading(), y)
                        self.assertEqual(play.visible, before + 1)
                        play.flip(v)
                        played += 1
        self.assertGreater(played, 40)


class Loops(unittest.TestCase):
    def test_all_rules_on_two_switches(self):
        for m in range(1, 16):
            legal = {x for x in range(4) if m >> x & 1}
            want = count_loops(puzzle_moves(legal, 2))
            self.assertEqual(count_loops(machine_moves(legal, 2, 3)), want)
            two = count_loops(machine_moves(legal, 2, 2))
            self.assertEqual(two, (1, 8) if m == 15 else want)

    def test_all_rules_on_three_switches(self):
        """Copies that are off are kept empty here, which keeps the number of states small."""
        rings = lost = 0
        for m in range(1, 256):
            legal = {x for x in range(8) if m >> x & 1}
            want = count_loops(puzzle_moves(legal, 3))
            self.assertEqual(count_loops(machine_moves(legal, 3, 3, blank=False)), want)
            rings += want[1] > 0
            lost += count_loops(machine_moves(legal, 3, 2, blank=False)) != want
        squares = [{0, 1 << i, 1 << j, 1 << i | 1 << j} for i, j in ((0, 1), (0, 2), (1, 2))]
        squares += [{x | 7 ^ max(s) for x in s} for s in squares]
        self.assertEqual(lost, sum(any(s <= {x for x in range(8) if m >> x & 1} for s in squares)
                                   for m in range(1, 256)))
        self.assertEqual((rings, lost), (4, 63))

    def test_ring(self):
        """Three switches that are never all in the same place have one loop, and the machine keeps it."""
        legal = {1, 2, 3, 4, 5, 6}
        self.assertEqual(count_loops(puzzle_moves(legal, 3)), (1, 1))
        self.assertEqual(count_loops(machine_moves(legal, 3, 3)), (1, 1))


if __name__ == "__main__":
    unittest.main()
