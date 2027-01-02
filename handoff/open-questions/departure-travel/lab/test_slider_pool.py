"""Checks for shared_bounds.md. About half a minute."""
import random
import unittest
from itertools import combinations

from slider_pool import (READERS, TEN, counterexample, false_pose, legal, obeys_rules, poses,
                         random_pattern, random_system, truth, weak_spot)


def wrong(pattern, seed, trials, settings, moments):
    rng, n = random.Random(seed), 0
    for _ in range(trials):
        z = random_system(rng, pattern, settings, moments)
        assert obeys_rules(z, pattern)
        n += false_pose(poses(z, pattern), truth(z)) is not None
    return n


class Pool(unittest.TestCase):
    def test_ten_sliders_never_lie(self):
        for size in ((100, 5, 7), (12, 40, 4), (12, 25, 8)):
            self.assertEqual(wrong(TEN, 1, *size), 0)

    def test_broken_versions_lie(self):
        late = {r: row[::-1] for r, row in TEN.items()}
        same = {r: [row[0], (row[1][0], True)] for r, row in TEN.items()}
        one = {r: [row[0], (4, row[1][1])] for r, row in TEN.items()}
        for pattern in (late, same, one):
            self.assertGreater(wrong(pattern, 1, 6, 40, 4), 0)

    def check(self, pattern):
        z, pose = counterexample(pattern)
        self.assertTrue(obeys_rules(z, pattern))
        self.assertNotIn(pose[:3], truth(z))
        self.assertTrue(legal(pose, poses(z, pattern)), pattern)

    def test_five_bounds_are_too_few(self):
        self.assertIsNone(weak_spot(TEN))
        for a in range(6):
            cut = {r: [e for e in row if e[0] != a] for r, row in TEN.items()}
            self.check(cut)
        for a, b in combinations(range(6), 2):
            join = {r: list(dict((a if c == b else c, up) for c, up in row).items())
                    for r, row in TEN.items()}
            self.check(join)
        rng = random.Random(2)
        for _ in range(200):
            self.check(random_pattern(rng, rng.randint(1, 5)))


if __name__ == "__main__":
    unittest.main()
