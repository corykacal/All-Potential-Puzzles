"""Independently check gluings, common slices and collapsing factors."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import unittest

if __package__:
    from .slider_stack import Slider, example
    from .gate_transport import invariants
else:
    from slider_stack import Slider, example
    from gate_transport import invariants


def sampled(generators, width):
    return {tuple(Q(part.count(i), 4) for i in range(width))
            for f in generators for part in combinations_with_replacement(f, 4)}


def at(slider, label):
    return sum(x*h for x, h in zip(label, slider.heights))


def normalize(x):
    return tuple(v/sum(x) for v in x)


class Stack(unittest.TestCase):
    def setUp(self):
        self.s = Slider('3/4', example())

    def test_coincident_and_crossing_intervals(self):
        s = self.s
        self.assertEqual([len(s.active(Q(i, 4))) for i in range(6)], [1, 2, 4, 3, 2, 0])
        self.assertEqual(s.spine, [Q(i, 8) for i in (0, 1, 2, 3, 4, 5, 6, 8)])
        self.assertEqual(len(s.heights), 8 + 2 + 1 + 3 + 2)
        self.assertEqual(len(s.facets), 7 + (2*4+1) + (2+1) + (3*3+1) + (2*3+1))
        # The entire label complex must still contract onto the spine.
        faces = {0}
        for f in s.facets:
            mask = sum(1 << i for i in f)
            part = mask
            while part:
                faces.add(part)
                part = (part - 1) & mask
        self.assertEqual(invariants(faces)[0], (1, 0, 0, 0))

    def test_sections_through_subdivisions(self):
        s = self.s
        for ticks in range(21):
            extra = Q(ticks, 16)
            level = s.theta - extra/2
            origins = set()
            for name in s.active(extra):
                _, _, base, width = s.parts[name]
                for v in sampled(base, width):
                    u = s.point(name, level, v)
                    support = {i for i, x in enumerate(u) if x}
                    self.assertTrue(any(support.issubset(face) for face in s.facets))
                    self.assertEqual(at(s, u), level)
                    self.assertEqual(sum(u), 1)
                    self.assertEqual(normalize(s.project(name, u)), v)
                    if v[0] == 1:
                        origins.add(u)
                    for other in s.active(extra):
                        if other != name:
                            self.assertEqual(normalize(s.project(other, u))[0], 1)
            self.assertEqual(len(origins), int(bool(s.active(extra))))

    def test_every_midpoint(self):
        s = self.s
        for u in sampled(s.facets, len(s.heights)):
            nontrivial = 0
            for name, (b, _, base, _) in s.parts.items():
                projection = s.project(name, u)
                self.assertGreaterEqual(sum(projection), at(s, u)-b)
                self.assertLessEqual(sum(projection), 1)
                support = {i for i, v in enumerate(projection) if v}
                self.assertTrue(any(support.issubset(face) for face in base))
                nontrivial += bool(support - {0})
            self.assertLessEqual(nontrivial, 1)

    def test_touching_endpoints_and_budget_guards(self):
        base = [(0,), (1,)]
        s = Slider(1, [('a', 0, 1, base), ('b', 1, 2, base)])
        self.assertEqual(s.active(1), ['b'])
        self.assertFalse(s.active(2))
        for start, stop in [(-1, 1), (1, 1), (0, 3)]:
            with self.assertRaises(ValueError):
                Slider(1, [('x', start, stop, base)])


if __name__ == '__main__':
    unittest.main()
