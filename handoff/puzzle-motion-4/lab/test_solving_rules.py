"""Checks for solving_rules.py.  Poses are flooded and homology is recomputed, independently of the constructions."""
import os
import random
import sys
import unittest
from itertools import combinations, product
from math import comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import solving_rules as S


def random_machine(rng, bars, rings, density):
    tracks = [S.bar(rng.randint(2, 4)) for _ in range(bars)] + [S.dial(4) for _ in range(rings)]
    rules = {(i, j): {x for x in product(tracks[i], tracks[j]) if rng.random() > density}
             for i, j in combinations(range(len(tracks)), 2)}
    poses = [p for p in product(*tracks)
             if all((p[i], p[j]) in ok for (i, j), ok in rules.items())]
    return tracks, rules, poses


class Bounds(unittest.TestCase):
    def test_cliques(self):
        """The clique complex of a graph with n vertices has no holes above n/2 - 1."""
        for n in range(1, 6):
            pairs = list(combinations(range(n), 2))
            for mask in range(1 << len(pairs)):
                joined = {frozenset(e) for k, e in enumerate(pairs) if mask >> k & 1}
                top = S.flag_top(range(n), joined)
                self.assertTrue(top is None or top <= n / 2 - 1)

    def test_half(self):
        """No homology above (N + c)/2, and the steps down obey the lemma at every pose."""
        rng = random.Random(5)
        sharp = set()
        for _ in range(140):
            bars, rings = rng.choice([(2, 0), (3, 0), (4, 0), (5, 0), (1, 1), (2, 1), (3, 1), (1, 2)])
            tracks, rules, poses = random_machine(rng, bars, rings, rng.choice([.05, .1, .15]))
            if not poses:
                continue
            half = (bars + 2 * rings) // 2
            b = S.betti(poses, tracks)
            self.assertFalse(any(b[half + 1:]))
            if len(b) > half and b[half]:
                sharp.add((bars, rings))
            heights = [{v: k for k, v in enumerate(t)} for t in tracks]
            for p in rng.sample(poses, min(25, len(poses))):
                top = S.flag_top(*S.descending(p, heights, tracks, rules))
                self.assertTrue(top is None or top <= half - 1)
        self.assertTrue({(2, 0), (3, 0), (1, 1)} <= sharp, sharp)


class Values(unittest.TestCase):
    def test_dials(self):
        for p, q in ((1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 1), (3, 3)):
            tracks, rules, pose = S.dials(p, q)
            b = S.betti(S.piece(pose, tracks, rules), tracks)
            want = [1] + [comb(p, k) + comb(q, k) for k in range(1, max(p, q) + 1)]
            self.assertEqual(b[:len(want)], want)
            self.assertFalse(any(b[len(want):]))
            self.assertEqual(S.product_of_questions([[2] * p, [2] * q]), (p + q, True))

    def test_bars(self):
        for d in (1, 2):
            tracks, rules, pose = S.bar_tori(d)
            poses = S.piece(pose, tracks, rules)
            full = [p for p in product(*tracks) if all((p[i], p[j]) in ok for (i, j), ok in rules.items())]
            self.assertEqual(len(full), len(poses))
            b = S.betti(poses, tracks)
            self.assertEqual(b[:d + 1], [1] + [2 * comb(d, k) for k in range(1, d + 1)])
            self.assertFalse(any(b[d + 1:]))

    def test_loose_parts(self):
        self.assertEqual(S.product_of_questions([[2, 2, 4], [2, 2, 4]]), (10, True))   # turning in space
        self.assertEqual(S.product_of_questions([[2, 4], [2, 4]]), (8, True))          # walls in one piece
        self.assertEqual(S.product_of_questions([[2, 2], [2, 2]]), (4, True))          # turning in the plane
        self.assertEqual(S.product_of_questions([[2], [2]]), (2, True))                # sliding in the plane


class Example(unittest.TestCase):
    def setUp(self):
        self.poses = S.piece((0, 0), *S.EXAMPLE)

    def test_three(self):
        self.assertEqual(len(self.poses), 13)
        self.assertEqual(S.betti(self.poses, S.EXAMPLE[0]), [1, 2])
        self.assertEqual(S.count_rules(self.poses, S.EXAMPLE[0]), 3)

    def test_ways(self):
        used = {1: 0, 2: 0, 3: 0}
        for s, g in product(self.poses, repeat=2):
            n, way = S.answer(s, g)
            used[n] += 1
            self.assertEqual((way[0], way[-1]), (s, g))
            for a, b in zip(way, way[1:]):
                self.assertIn(b, S.example_neighbours(a))
        self.assertEqual(used, {1: 121, 2: 44, 3: 4})

    def test_steady(self):
        """Inside one rule neighbouring questions get ways of the same kind.  At a red pose rule 1 jumps."""
        jumps = 0
        for s, g in product(self.poses, repeat=2):
            n, way = S.answer(s, g)
            for t in S.example_neighbours(s):
                m, other = S.answer(t, g)
                same = S.tighten([t] + way) == S.tighten(other)
                if m == n:
                    self.assertTrue(same)
                elif not same:
                    jumps += 1
            for h in S.example_neighbours(g):
                m, other = S.answer(s, h)
                if m == n:
                    self.assertEqual(S.tighten(way + [h]), S.tighten(other))
        self.assertGreater(jumps, 0)


class HeadMachine(unittest.TestCase):
    @staticmethod
    def halts(program, tape, start, halting):
        pos, state, tape, seen = 0, start, list(tape), set()
        while (pos, state, tuple(tape)) not in seen:
            seen.add((pos, state, tuple(tape)))
            if state in halting:
                return True
            written, state, move = program[state, tape[pos]]
            tape[pos] = written
            pos += move
        return False

    def test_random_programs(self):
        rng = random.Random(2)
        seen = {True: 0, False: 0}
        while min(seen.values()) < 12:
            # end marks turn the head around, so it never leaves the tape
            program = {}
            for q in "ABC":
                program[q, "L"] = ("L", rng.choice("ABCH"), 1)
                program[q, "R"] = ("R", rng.choice("ABCH"), -1)
                for a in "01":
                    program[q, a] = (rng.choice("01"), rng.choice("ABCABCH"), rng.choice((1, -1)))
            tape = ("L",) + tuple(rng.choice("01") for _ in range(3)) + ("R",)
            stops = self.halts(program, tape, "A", {"H"})
            if seen[stops] >= 12:
                continue
            seen[stops] += 1
            tracks, rules, pose = S.head_machine(program, ("0", "1", "L", "R"), tape, "A", {"H"})
            X = S.piece(pose, tracks, rules)
            levels = S.cubes(X, tracks, top=2)
            self.assertTrue(len(levels) < 3 or not levels[2])
            self.assertEqual(len(levels[1]) - len(X) + 1, 0 if stops else 1)
            tracks, rules, pose = S.head_machine(program, ("0", "1", "L", "R"), tape, "A", {"H"}, extra=1)
            b = S.betti(S.piece(pose, tracks, rules), tracks)
            self.assertEqual(b[1], 2 if stops else 1)


if __name__ == "__main__":
    unittest.main()
