"""Fast regression tests by default. Pass --full for all four census rows."""

import sys
import unittest
from itertools import combinations

if __package__:
    from . import track_languages as tl
else:
    import track_languages as tl


FULL = False
EXPECTED = {
    (4, 0, 4, 3): (220, 60, 67, 153, 0, 23, 20, 1, 91),
    (5, 2, 4, 3): (7770, 2579, 5661, 2109, 0, 53, 45, 3, 194),
    (5, 2, 4, 4): (66045, 9898, 30241, 35804, 0, 668, 53, 1, 443),
    (6, 2, 4, 3): (138415, 54319, 120079, 18334, 2, 60, 82, 3, 481),
}


def accepts(machine, word):
    state = 1
    for h in word:
        delta = h - machine.levels[state]
        if abs(delta) != 1:
            return False
        state = machine.edges[state][int(delta < 0)]
        if state == 0:
            return False
    return state == machine.goal


class TrackLanguageTests(unittest.TestCase):
    def test_scores(self):
        for row, count in zip(tl.ROWS, (12, 37, 37, 95)):
            options = list(tl.scores(*row[:3]))
            self.assertEqual(count, len(set(options)))
            self.assertEqual(count, len(options))
            self.assertEqual(() in options, row[1] == 0)

    def test_branching_and_repeated_exit(self):
        a = tl.track(6, (3, 2))
        self.assertFalse(accepts(a, (1, 2, 3, 4, 5, 6)))
        optimum = (1, 2, 3, 2, 3, 4, 5, 6)
        self.assertEqual(tl.witness(a), optimum)
        self.assertTrue(accepts(a, optimum + (5, 6)))
        self.assertTrue(accepts(a, (1, 0) + optimum))
        self.assertFalse(accepts(a, optimum + (5,)))

    def test_minimization_against_pairwise_language_differences(self):
        singles = [tl.track(4, t) for t in tl.scores(4, 0, 4)]
        pairs = [tl.intersect(x, y) for x, y in combinations(singles, 2)]
        keys = [tl.signature(m) for m in pairs]
        self.assertLess(len(set(keys)), len(keys))
        for i, j in combinations(range(len(pairs)), 2):
            # Search the two unminimized machines directly for any disagreement.
            a, b = pairs[i], pairs[j]
            same = tl.witness(a, b) is None and tl.witness(b, a) is None
            self.assertEqual(keys[i] == keys[j], same, (i, j))

    def test_hidden(self):
        a, b, c = (tl.track(6, turns) for turns in ((3, 2), (3, 2, 5, 1), (4, 1, 3, 2)))
        pairs = [tl.intersect(x, y) for x, y in combinations((a, b, c), 2)]
        full = tl.intersect(pairs[0], c)
        self.assertEqual([m.distance for m in pairs], [20, 18, 30])
        self.assertEqual(full.distance, 30)
        self.assertEqual(tl.witness(full), tuple(map(int, "123234323212323454323212323456")))
        self.assertEqual(tl.signature(full), tl.signature(tl.intersect(pairs[2], a)))
        diffs = [tl.witness(m, full) for m in pairs]
        self.assertEqual(list(map(len, diffs)), [20, 18, 36])
        self.assertEqual(diffs[2], tuple(map(int, "123234323212323454323212343212323456")))
        for pair, word in zip(pairs, diffs):
            self.assertTrue(accepts(pair, word))
            self.assertFalse(accepts(full, word))
            self.assertIsNone(tl.witness(full, pair))

    def test_census(self):
        self.assertEqual(tl.ROWS, tuple(EXPECTED))
        for row in tl.ROWS if FULL else tl.ROWS[:1]:
            with self.subTest(row=row):
                hidden = []
                self.assertEqual(tl.census(*row, examples=hidden), EXPECTED[row])
                self.assertEqual(len(hidden), EXPECTED[row][4])
                if row[0] == 6:
                    self.assertEqual([parts for parts, _, _ in hidden], [
                        ((3, 2), (3, 2, 5, 1), (4, 1, 3, 2)),
                        ((4, 3), (4, 3, 5, 2), (5, 1, 4, 3)),
                    ])
                    for _, word, differences in hidden:
                        self.assertEqual(len(word), 30)
                        self.assertEqual(sorted(len(w) for _, w in differences), [18, 20, 36])


if __name__ == "__main__":
    if "--full" in sys.argv:
        sys.argv.remove("--full")
        FULL = True
    unittest.main()
