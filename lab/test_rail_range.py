"""Infer a rail price range and check exact replays against independent readings."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
import unittest

if __package__:
    from .box_readings import travel
    from .rail_range import infer
    from .test_box_readings import endpoint_dp, words
else:
    from box_readings import travel
    from rail_range import infer
    from test_box_readings import endpoint_dp, words


def paired(delta):
    """One common slider plus two private ones, the second shifted by delta."""
    def measure(word):
        n = len(word)
        return (5 if n == 1 else n+5) + delta * word.count(1)
    return measure


def five_cubes(word):
    # At accounting rate zero, singleton 15, adjacent saving 11,
    # one-letter gap saving 1 and no savings on longer gaps.
    n = len(word)
    return 15 if n == 1 else 3*n+13


class RailRangeTests(unittest.TestCase):
    def check_range(self, k, measure, expected, positive=True):
        result = infer(k, measure, positive=positive)
        self.assertEqual((result.low, result.high, result.left, result.right), expected)
        self.assertIsInstance(result.low, Q)
        self.assertIsInstance(result.high, Q)
        self.assertIsInstance(result.left, bool)
        self.assertIsInstance(result.right, bool)
        lo, hi = map(Q, expected[:2])
        left, right = expected[2:]
        candidates = {lo, hi, (lo+hi)/2, (lo+2*hi)/3, lo-Q(1, 11), hi+Q(1, 13), Q(0)}
        for p in sorted(candidates):
            with self.subTest(rail=p, positive=positive):
                if p < lo or p > hi or (p == lo and not left) or (p == hi and not right):
                    with self.assertRaises(ValueError):
                        result.realize(p)
                    continue
                boxes = result.realize(p)
                self.assertEqual(len(boxes), k)
                dim = len(boxes[0])
                for box in boxes:
                    self.assertEqual(len(box), dim)
                    self.assertTrue(any(a > 0 for a, _ in box))
                    for a, b in box:
                        self.assertGreaterEqual(a, 0)
                        if positive:
                            self.assertLess(a, b)
                        else:
                            self.assertLessEqual(a, b)
                for x, y in combinations(boxes, 2):
                    self.assertTrue(any(b < c or d < a for (a, b), (c, d) in zip(x, y)))
                for n in (1, 3, 5):
                    for word in words(k, n):
                        self.assertEqual(travel(word, boxes, p), measure(word), word)
                # Replay longer words independently by endpoint dynamic programming.
                if k >= 2:
                    for shift in range(k):
                        word = tuple((i+shift) % k for i in range(21))
                        self.assertEqual(endpoint_dp(word, boxes, p, [1]*dim), measure(word))

    def test_singleton_and_degenerate_relaxation(self):
        boxes = [[(1, 2)], [(3, 4)]]

        def measure(w):
            return endpoint_dp(w, boxes, 1, [1])

        self.check_range(2, measure, (1, 1, True, True))
        self.check_range(2, measure, (0, 1, False, True), positive=False)

    def test_positive_entries_but_no_separation(self):
        # At P=1 every entry in the empty-neutral matrix is one.
        # The boxes touch in both directions even though the matrix is positive.
        self.check_range(2, paired(0), (0, 1, False, False))

    def test_upper_endpoint_attained(self):
        # Shifting just one private slider keeps a gap at P=1.
        self.check_range(2, paired(1), (0, 1, False, True))

    def test_five_cubes(self):
        # The only all-high coefficient is P-1. Each all-but-one
        # coefficient is 3-P, and these gaps are needed for separation.
        self.check_range(5, five_cubes, (1, 3, True, False))

    def test_four_openings_program_both_endpoints(self):
        for lo, hi in [(1, 3), (Q(1, 3), Q(5, 7)), (2, 2)]:
            for closed in [False, True]:
                if lo == hi and not closed:
                    continue

                def measure(w, p=lo):
                    # One common slider and one per proper high set.
                    masks = (15, 14, 1, 6, 10, 12)
                    gaps = [2*(hi-p), p-lo]+[hi+int(closed)-p]*4
                    offsets = [g+(h != 15) for g, h in zip(gaps, masks)]
                    cubes = [[(d, d+1) if (h >> i) & 1 else (0, 1)
                              for h, d in zip(masks, offsets)] for i in range(4)]
                    return travel(w, cubes, p, [Q(1, 2)]*6)

                self.check_range(4, measure, (lo, hi, True, closed))
                for w in words(4, 5):
                    self.assertEqual(measure(w), measure(w, (hi+lo)/2))
                    if closed:
                        self.assertEqual(measure(w), measure(w, hi))

    def test_independent_layouts(self):
        rng = Random(2417)
        for k in range(1, 5):
            for _ in range(6):
                source = [[(1+2*i, 2+2*i)]+[tuple(sorted(rng.sample(range(9), 2)))
                                            for _ in range(3)] for i in range(k)]
                costs = [rng.randrange(1, 6) for _ in range(4)]
                p = Q(rng.randrange(1, 10), 3)

                def measure(w):
                    return endpoint_dp(w, source, p, costs)

                restored = infer(k, measure).realize(p)
                for w in words(k, 5 if k > 1 else 1):
                    self.assertEqual(measure(w), travel(w, restored, p))

    def test_inconsistent_probes(self):
        for prices in [(8, 8, 12, 12, 16), (3, 3, 2, 2, 1), (0, 0, 0, 0, 0)]:
            probes = dict(zip(((0,), (1,), (0, 1, 0), (1, 0, 1), (0, 1, 0, 1, 0)), prices))
            with self.assertRaises(ValueError):
                infer(2, probes.__getitem__)
        self.assertEqual(str(infer(2, lambda w: 2*len(w)+6, positive=False)), "(0, 2)")

    def test_pairwise_checks_miss_a_joint_obstruction(self):
        highs = ({0, 1}, {0, 2}, {1}, {2})
        boxes = [[(2, 3) if a in high else (0, 1) for high in highs] for a in range(3)]
        for a, b in combinations(range(3), 2):
            self.assertTrue(any(a in s and b not in s for s in highs))
            self.assertTrue(any(b in s and a not in s for s in highs))

        def measure(w):
            return endpoint_dp(w, boxes, 1, [1]*4)

        self.check_range(3, measure, (1, 1, True, True))
        self.check_range(3, measure, (0, 1, False, True), positive=False)


if __name__ == '__main__':
    unittest.main()
