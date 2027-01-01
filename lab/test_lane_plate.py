"""Audit the compiler independently from its normal-plane bound."""
from fractions import Fraction as Q
from itertools import product
import unittest

if __package__:
    from .lane_plate import compile_tracks, strokes, shortest, field
else:
    from lane_plate import compile_tracks, strokes, shortest, field


def ray_hits_box_tube(segment, center, direction, radius):
    """Exact feasibility of |start + s*delta - center - t*ray| <= radius.

    Eliminate t >= 0, then intersect scalar constraints on 0 <= s <= 1.
    """
    lower = [(0, 0)]
    upper = []
    constraints = []
    for a, b, c, e in zip(*segment, center, direction):
        if not e:
            constraints.extend(((b-a, c+radius-a), (a-b, a+radius-c)))
        else:
            slope = Q(b-a, e)
            low, high = sorted((Q(a-c-radius, e), Q(a-c+radius, e)))
            lower.append((slope, low))
            upper.append((slope, high))
    for (u, v), (w, z) in product(lower, upper):
        constraints.append((u-w, z-v))
    left, right = 0, 1
    for a, b in constraints:
        if a > 0:
            right = min(right, Q(b, a))
        elif a < 0:
            left = max(left, Q(b, a))
        elif b < 0:
            return False
    return left <= right


class LanePlate(unittest.TestCase):
    def setUp(self):
        cycle = 2, 3, 1
        self.tracks = (compile_tracks((cycle, (None, None, 3))),
                       compile_tracks(((1, 2, 3), cycle)))

    def test_pair(self):
        word = shortest(self.tracks, (1, 1), (1, 2))
        self.assertEqual(word, (1, 0, 2, 3, 0, 1))
        self.assertEqual(shortest(self.tracks, (1, 2), (1, 1)), word[::-1])
        self.assertEqual(shortest(self.tracks, (1, 1), (1, 1)), ())
        locked = compile_tracks(((1, None),))
        self.assertIsNone(shortest([locked], (1,), (2,)))

    def test_all_partial_rows(self):
        count = 0
        for row in product([None, 1, 2, 3, 4], repeat=4):
            target = {i: j for i, j in enumerate(row, 1) if j is not None}
            if len(set(target.values())) != len(target):
                with self.assertRaises(ValueError):
                    compile_tracks((row,))
            else:
                count += 1
                tracks = compile_tracks((row,), n=5)
                m = strokes(tracks)
                self.assertEqual(m.get(0, {}), target)
                self.assertEqual(m.get(1, {}), {j: j for j in target.values()})
        self.assertEqual(count, 209)

    def test_field(self):
        for tracks in self.tracks:
            for a, b in tracks:
                self.assertIsNone(field(tracks, tuple(Q(i+j, 2) for i, j in zip(a, b))))
            for d in product([0, 13, 20, 40], [0, 19, 49, 96], [3, 7, 11]):
                c, e, h = field(tracks, d)
                self.assertTrue(all(abs(x-y) <= h/2 for x, y in zip(c, d)))
                for segment in tracks:
                    self.assertFalse(ray_hits_box_tube(segment, c, e, 3*h))

    def test_ray_oracle(self):
        segment = (0, 0, 4), (2, 4, 8)
        for sign in [-1, 1]:
            self.assertEqual(ray_hits_box_tube(segment, (1, 2, 1), (0, 0, sign), 0),
                             sign == 1)
        point = ((1, 1, 1),)*2
        self.assertIsNone(field([point], point[0]))
        self.assertIsNotNone(field([point], (1, 1, 2)))


if __name__ == '__main__':
    unittest.main()
