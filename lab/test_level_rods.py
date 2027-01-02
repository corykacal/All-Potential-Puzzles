# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""Short checks of lab/level_rods.py. Run `python -B lab/test_level_rods.py`."""
import random
import unittest
from fractions import Fraction as Q

import level_rods as L


class LevelRods(unittest.TestCase):
    def test_a_rod_leans_in_the_old_box(self):
        self.assertGreater(L.leaning_rod(6, Q(1, 10)), 0)
        self.assertIsNone(L.leaning_rod(3, Q(1, 10)))

    def test_rules_give_the_same_routes(self):
        rng = random.Random(1)
        lists = [[], [[(0, True)]], [[(0, True)], [(0, False)]], [[(0, True), (1, False), (2, True)]],
                 [[(0, True), (1, True)], [(0, False), (1, False)]]]
        lists += [L.random_rules(rng, 3, k) for k in (1, 2, 2, 2)]
        for rules in lists:
            self.assertTrue(L.same_puzzle(3, rules), rules)

    def test_a_missing_ban_is_noticed(self):
        rows, cols, top, ban = L.machine(2, [[(0, True), (1, True)]])
        good = L.whole_classes(rows, cols, top, ban)
        loose = L.whole_classes(rows, cols, top, {b for b in ban if b[:2] != (("v", 0), ("u", 0))})
        self.assertFalse(any(s[:2] == (0, 0) for s in good))
        self.assertTrue(any(s[:2] == (0, 0) for s in loose))

    def test_solids_touch_only_at_forbidden_places(self):
        rng = random.Random(2)
        for k in (1, 2):
            self.assertTrue(L.solids_match(*L.machine(3, L.random_rules(rng, 3, k))))

    def test_turned_bars(self):
        rng = random.Random(3)
        x, y, z = L.worst_errors(rng, 40)
        self.assertTrue(x < Q(3, 2) and y < Q(9, 2) and z < Q(13, 2))
        self.assertTrue(L.bumps_meet(rng, 40))


if __name__ == "__main__":
    unittest.main()
