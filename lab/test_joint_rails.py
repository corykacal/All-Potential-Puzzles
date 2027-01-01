"""Joint price tests, including two attainable corners and no other boundary points."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import unittest

if __package__:
    from .box_readings import count, travel
    from .joint_rails import joint
    from .test_box_readings import endpoint_dp, words
else:
    from box_readings import count, travel
    from joint_rails import joint
    from test_box_readings import endpoint_dp, words


def alternating(row, word):
    if len(word) == 1:
        return row[word[0]]
    return row[2+word[0]] + ((len(word)-3)//2)*(row[4]-row[2])


def cube_bills(lo, hi, w):
    # Evaluate one member of the four-label family at rail price lo.
    high = (15, 14, 1, 6, 10, 12)
    d = [2*(hi-lo), 1] + [hi-lo+2]*4
    cubes = [[(s, s+1) if h >> i & 1 else (0, 1) for h, s in zip(high, d)]
             for i in range(4)]
    return travel(w, cubes, lo, [Q(1, 2)]*6)


class JointTests(unittest.TestCase):
    def check(self, k, measure, points, positive=True):
        seen = set()

        def query(w):
            self.assertNotIn(w, seen)
            seen.add(w)
            return measure(w)

        result = joint(k, query, positive)
        self.assertEqual(len(seen), count(k))
        for point, possible in points:
            self.assertEqual(point in result, possible)
            if not possible:
                with self.assertRaises(ValueError):
                    result.realize(point)
                continue
            boxes, rates = result.realize(point)
            self.assertTrue(all(v > 0 for row in rates for v in row))
            self.assertTrue(all(len(boxes[0]) == len(row) for row in rates))
            if positive:
                self.assertTrue(all(lo < hi for box in boxes for lo, hi in box))
            for n in (1, 3, 5):
                for w in words(k, n):
                    actual = tuple(endpoint_dp(w, boxes, p, r) for p, r in zip(point, rates))
                    self.assertEqual(actual, measure(w))
        return result

    def test_two_distinct_corners(self):
        def measure(w):
            return (cube_bills(1, 3, w), cube_bills(5, 9, w))

        low, high = (1, 5), (3, 9)
        checks = []
        for p in product((1, Q(3, 2), 3), (5, 8, 9)):
            checks.append((p, p in (low, high) or (1 < p[0] < 3 and 5 < p[1] < 9)))
        result = self.check(4, measure, checks)
        self.assertEqual((result.low, result.high), (low, high))
        self.assertTrue(result.left and result.right)

    def test_joint_endpoint_failure(self):
        rows = [(11, 15, 23, 25, 31), (6, 7, 10, 11, 13)]
        fit = self.check(2, lambda w: tuple(alternating(r, w) for r in rows),
                         [((1, Q(1, 2)), True), ((3, 1), False), ((2, 1), False)])
        self.assertFalse(fit.left or fit.right)

    def test_singleton(self):
        rows = [(5, 7, 9, 10, 12), (10, 15, 19, 21, 25)]
        fit = self.check(2, lambda w: tuple(alternating(r, w) for r in rows),
                         [((1, 2), True), ((1, 1), False)])
        self.assertEqual(fit.low, fit.high)

    def test_reject(self):
        rows = [(11, 15, 23, 25, 31), (5, 7, 9, 10, 12)]
        for positive in (True, False):
            with self.assertRaises(ValueError):
                joint(2, lambda w: tuple(alternating(r, w) for r in rows), positive)
        with self.assertRaises(ValueError):
            joint(2, lambda w: [])
        with self.assertRaises(ValueError):
            joint(2, lambda w: (5,) if w == (0,) else (7, 7))

    def test_arbitrary_price_rows(self):
        rng = Random(429)
        for _ in range(5):
            source = [[(1+2*i, 2+2*i)] + [tuple(sorted(rng.sample(range(7), 2)))
                                           for _ in range(3)] for i in range(3)]
            meters = [[rng.randrange(1, 5) for _ in range(4)] for _ in range(3)]
            rails = (1, 3, Q(2, 3))

            def bills(w):
                return tuple(travel(w, source, p, r) for p, r in zip(rails, meters))

            self.check(3, bills, [(rails, True)])


if __name__ == '__main__':
    unittest.main()
