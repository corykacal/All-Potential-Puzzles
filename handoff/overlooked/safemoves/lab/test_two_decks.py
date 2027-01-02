#!/usr/bin/env python3
"""Checks for lab/two_decks.py and the section on two decks in research/bars/relay_bars.md.

Legal poses, plays and the cubes of both machines are listed here from the blocked pairs alone.  Standard library only.
"""
import random
import sys
import unittest
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import crossbar  # noqa: E402
import two_decks as td  # noqa: E402


def legal_poses(sizes, blocked):
    return {p for p in product(*map(range, sizes)) if not any(p[i] == a and p[j] == b for i, a, j, b in blocked)}


def steps(p):
    for i, a in enumerate(p):
        for b in (a - 1, a + 1):
            yield i, p[:i] + (b,) + p[i + 1:]


def sample(rng, bars, most):
    sizes = [rng.randint(1, most) for _ in range(bars)]
    share = rng.choice((.1, .2, .35, .5))
    blocked = [(i, a, j, b) for i, j in combinations(range(bars), 2) for a in range(sizes[i]) for b in range(sizes[j])
               if rng.random() < share]
    return sizes, blocked


def boards(rng, number, bars, most, crossing=9):
    """Random machines with their two decks."""
    while number:
        sizes, blocked = sample(rng, bars, most)
        poses = sorted(legal_poses(sizes, blocked))
        if poses and len(td.reservations(sizes, blocked)) <= crossing:
            data = {"sizes": sizes, "blocked": blocked, "start": list(rng.choice(poses)), "goal": list(rng.choice(poses))}
            td.check(data)
            yield data, td.decks(data)
            number -= 1


def rank(rows):
    """Rank over the field with two elements of a matrix whose rows are integers."""
    lead = {}
    for row in rows:
        while row:
            top = row.bit_length()
            if top not in lead:
                lead[top] = row
                break
            row ^= lead[top]
    return len(lead)


def holes(poses):
    """Betti numbers over two elements of the complex of all cubes with legal corners."""
    layers, layer = [], {(p, ()) for p in poses}
    while layer:
        layers.append(sorted(layer))
        layer = {(p, axes + (i,)) for p, axes in layer for i in range(axes[-1] + 1 if axes else 0, len(p))
                 if (p[:i] + (p[i] + 1,) + p[i + 1:], axes) in layer}
    ranks = [0]
    for low, high in zip(layers, layers[1:]):
        number = {c: k for k, c in enumerate(low)}
        ranks.append(rank(sum(1 << number[q, axes[:k] + axes[k + 1:]] for k, i in enumerate(axes)
                              for q in (p, p[:i] + (p[i] + 1,) + p[i + 1:])) for p, axes in high))
    ranks.append(0)
    out = [len(layer) - ranks[k] - ranks[k + 1] for k, layer in enumerate(layers)]
    while len(out) > 1 and not out[-1]:
        out.pop()
    return out


class TwoDecks(unittest.TestCase):
    def test_exact(self):
        """Every pose is shown, the crossing bars move freely behind it, and every move of an old bar can be made."""
        for data, board in boards(random.Random(1), 150, 3, 4):
            rows, old = board["rows"], legal_poses(data["sizes"], data["blocked"])
            new = legal_poses(board["sizes"], td.contacts(board))
            behind = {}
            for p in new:
                behind.setdefault(p[:rows], set()).add(p)
            self.assertEqual(set(behind), old)
            self.assertTrue({tuple(board["start"]), tuple(board["goal"])} <= new)
            for r, poses in behind.items():
                todo = [next(iter(poses))]
                seen = set(todo)
                for p in todo:
                    for _, q in steps(p):
                        if q in poses and q not in seen:
                            seen.add(q)
                            todo.append(q)
                self.assertEqual(seen, poses)
                for i, s in steps(r):
                    if s in old:
                        self.assertTrue(any(s + p[rows:] in new for p in poses))

    def test_two_directions(self):
        """Contacts join an old bar and a crossing bar only, and the crossbar accepts the board."""
        for data, board in boards(random.Random(2), 60, 4, 3):
            self.assertTrue(all(i < board["rows"] <= j for i, _, j, _ in td.contacts(board)))
            self.assertTrue(all(n == 2 for n in board["sizes"][board["rows"]:]))
            if len(board["sizes"]) > board["rows"]:
                crossbar.layout(board)

    def test_lengths(self):
        """The old bars make as many moves as before, and all moves together are at most three times as many."""
        solved = 0
        for data, board in boards(random.Random(3), 400, 3, 4):
            far = td.distance(data["sizes"], data["blocked"], data["start"], data["goal"])
            pairs = td.contacts(board)
            self.assertEqual(far, td.distance(board["sizes"], pairs, board["start"], board["goal"], board["rows"]))
            every = td.distance(board["sizes"], pairs, board["start"], board["goal"])
            if far is None:
                self.assertIsNone(every)
            else:
                self.assertLessEqual(every, 3 * far)
                solved += far > 2
        self.assertGreater(solved, 30)

    def test_shape(self):
        """The cubes of both machines have the same number of pieces, loops and hollows."""
        seen = set()
        for bars, most, number in ((3, 4, 60), (4, 2, 20), (4, 3, 15)):
            for data, board in boards(random.Random(4), number, bars, most, 7):
                old = holes(legal_poses(data["sizes"], data["blocked"]))
                self.assertEqual(old, holes(legal_poses(board["sizes"], td.contacts(board))))
                seen.add(tuple(old))
        self.assertTrue(any(len(b) > 1 for b in seen))
        demo = td.decks(td.DEMO)
        self.assertEqual(holes(legal_poses(td.DEMO["sizes"], td.DEMO["blocked"])),
                         holes(legal_poses(demo["sizes"], td.contacts(demo))))

    def test_demo(self):
        """Three bars of which no two may stand in the middle, here and in the solver of the crossbar."""
        board = td.decks(td.DEMO)
        self.assertEqual(len(board["sizes"]), 5)
        self.assertEqual(crossbar.solve(board)["distance"], "10")
        self.assertIn("6 moves before. In two decks 10 moves", td.report(td.DEMO))

    def test_bad_lists(self):
        for change in ({"blocked": [[0, 3, 1, 0]]}, {"blocked": [[0, 1, 0, 2]]}, {"start": [1, 1, 0]}):
            with self.assertRaises(ValueError):
                td.check(td.DEMO | change)


if __name__ == "__main__":
    unittest.main()
