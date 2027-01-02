#!/usr/bin/env python3
"""Checks for lab/greedy_warning.py.

Greedy play, distances and medians are recomputed here from the legal poses alone.  Standard library only, deterministic.
"""
import random
import sys
import unittest
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import greedy_warning as cc  # noqa: E402
import pair_gates as pg  # noqa: E402


def legal_poses(machine):
    return {p for p in product(*map(range, machine.sizes))
            if not any((p[i], p[j]) in cells for (i, j), cells in machine.studs.items())}


def pieces(poses):
    left = set(poses)
    while left:
        piece = [left.pop()]
        for p in piece:
            for q in cc.steps(p):
                if q in left:
                    left.discard(q)
                    piece.append(q)
        yield set(piece)


def always_helpful(piece):
    return all(p == q or cc.helpful(piece, p, q) for p in piece for q in piece)


def sample(rng):
    bars = rng.choice((2, 3, 3, 4))
    machine = pg.Machine([rng.randint(1, 4 if bars < 4 else 3) for _ in range(bars)], [], {})
    share = rng.random() * .5
    for i, j in combinations(range(bars), 2):
        for a, b in product(range(machine.sizes[i]), range(machine.sizes[j])):
            if rng.random() < share:
                machine.add(i, a, j, b)
    return machine


class GreedyWarning(unittest.TestCase):
    def test_random_machines(self):
        """The program finds a trap exactly in the pieces where some pose has no helpful move toward some other."""
        rng, count = random.Random(1), [0, 0]
        for _ in range(1500):
            machine = sample(rng)
            for piece in pieces(legal_poses(machine)):
                good, stuck = always_helpful(piece), cc.trap(piece)
                count[good] += 1
                self.assertEqual(good, stuck is None)
                if stuck:
                    here, goal = stuck
                    self.assertIn(here, piece)
                    self.assertIn(goal, piece)
                    self.assertEqual(cc.helpful(piece, here, goal), [])
                if not cc.loose_contacts(machine):
                    self.assertTrue(good)
        self.assertGreater(min(count), 200)

    def test_distances(self):
        rng = random.Random(2)
        for _ in range(200):
            machine = sample(rng)
            for piece in pieces(legal_poses(machine)):
                start = min(piece)
                far = cc.distances(machine, start)
                self.assertEqual(set(far), piece)
                if always_helpful(piece):
                    self.assertTrue(all(d == cc.gap(start, p) for p, d in far.items()))

    def test_wrong_step(self):
        machine = pg.Machine([2, 3], [], {(0, 1): [(0, 1)]})
        far = cc.distances(machine, (0, 0))
        self.assertEqual((far[1, 2], far[0, 2], cc.gap((1, 2), (0, 0))), (3, 4, 3))
        self.assertEqual(cc.loose_contacts(machine), {(0, 1): [(0, 1)]})

    def test_contacts_that_never_matter(self):
        """A wall across a whole track and a contact behind another one are not corners, and greedy play still works."""
        wall = pg.Machine([2, 3], [], {(0, 1): [(0, 1), (1, 1)]})
        hidden = pg.Machine([2, 3, 2], [], {(0, 1): [(0, 1)], (1, 2): [(1, 0), (2, 0), (1, 1), (2, 1)]})
        for machine in (wall, hidden):
            self.assertTrue(cc.loose_contacts(machine))
            self.assertTrue(all(always_helpful(piece) for piece in pieces(legal_poses(machine))))

    def test_puzzles(self):
        """The puzzles named in the note."""
        back = {}
        for name in cc.EXAMPLES:
            machine, start, goal = cc.EXAMPLES[name][1]()
            far = cc.distances(machine, start)
            last = cc.nearest(far, start, goal)
            back[name] = (far[last], far[last] - cc.gap(start, last), bool(cc.loose_contacts(machine)), bool(cc.trap(far)))
        self.assertEqual(back["two_places"], (6, 0, False, False))
        self.assertEqual(back["cam_bank"], (9, 4, True, True))
        self.assertEqual(back["rings"][0], 2 * (2 ** 4 - 1))
        self.assertEqual([back[f"slider_{k}"][0] for k in range(4)], [5, 12, 25, 43])
        self.assertTrue(all(back[f"slider_{k}"][3] for k in range(4)))

    def test_lanes(self):
        """The contact list of the slider board against the covered cells."""
        machine, start, _ = cc.site(3)
        rng, pose = random.Random(4), tuple(start)
        for _ in range(3000):
            pose = rng.choice([q for q in cc.steps(pose) if all(0 <= a < n for a, n in zip(q, machine.sizes))
                               and not any((q[i], q[j]) in cells for (i, j), cells in machine.studs.items())])
            covered = [(k, lane) if axis == "x" else (lane, k) for (axis, lane, size), t in zip(cc.SITE, pose)
                       for k in range(t, t + size)]
            self.assertEqual(len(covered), len(set(covered)))

    def test_file(self):
        machine, start, goal = cc.load('{"sizes": [2, 3], "blocked": [[1, 1, 0, 0]], "start": [0, 0], "goal": [null, 2]}')
        self.assertIn("Greedy play can fail", cc.report(machine, start, goal))
        self.assertIn("WARNING", cc.report(pg.Machine([2, 3], [], {(0, 1): [(0, 0)]})))
        with self.assertRaises(ValueError):
            cc.load('{"sizes": [2, 3], "blocked": [[0, 2, 1, 0]]}')


if __name__ == "__main__":
    unittest.main()
