"""Tests for lab/flat_puzzles.py. Run with: py -3 -B lab/test_flat_puzzles.py"""
import random
import unittest

from flat_puzzles import all_pairs, check, groups, legal, sharp, table_rules, tray


class FlatPuzzles(unittest.TestCase):
    def test_every_puzzle_on_two_pieces(self):
        for positions in all_pairs():
            faults, size = check(tray(2, table_rules(2, positions)), positions)
            self.assertEqual(faults, [], positions)
            self.assertEqual(size > 0, bool(positions))

    def test_rules_on_three_pieces(self):
        rng = random.Random(7)
        letters = [(i, v) for i in range(3) for v in (False, True)]
        for _ in range(25):
            rules = [frozenset(rng.sample(letters, rng.randint(1, 4))) for _ in range(rng.randint(0, 3))]
            for last in (True, False):
                faults, _ = check(tray(3, rules, last=last), legal(3, rules))
                self.assertEqual(faults, [], rules)

    def test_number_of_tiles(self):
        rules = [{(0, True), (2, False)}, {(1, True)}, {(0, True), (0, False)}]
        self.assertEqual(len(sharp(rules)), 2)
        self.assertEqual(len(tray(3, rules).names), 3 + 2 * 3 * 2)
        self.assertEqual(len(tray(3, rules, last=False).names), 3 + 2 * 3 * 2 - 2)

    def test_tiles_are_whole_and_flat(self):
        box = tray(3, [{(0, True), (1, True), (2, True)}, {(0, False), (1, False), (2, False)}])
        for cells in box.cells:
            near = {c: [d for d in cells if abs(c[0] - d[0]) + abs(c[1] - d[1]) == 1] for c in cells}
            self.assertEqual(len(set(groups(cells, near).values())), 1)

    def test_each_feature_is_needed(self):
        rules = [{(0, True), (1, True), (2, True)}]
        wanted = legal(3, rules)

        def kinds(**without):
            return {fault[0] for fault in check(tray(3, rules, **without), wanted)[0]}

        self.assertEqual(kinds(), set())
        self.assertIn("readings", kinds(pin=False))
        self.assertIn("leaves home", kinds(bump=False))
        self.assertIn("readings", kinds(notch=False))


if __name__ == "__main__":
    unittest.main()
