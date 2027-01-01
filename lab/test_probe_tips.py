"""Check whole hull expansions against independent supporting-plane tests."""
from fractions import Fraction as F
import unittest

if __package__:
    from .probe_tips import Solid, add, dot, housing, ordinary, support_tests, tips
else:
    from probe_tips import Solid, add, dot, housing, ordinary, support_tests, tips


def admitted(hulls, point):
    return any(all(dot(normal, point) <= bound for normal, bound in planes) for planes in hulls)


class Probe(unittest.TestCase):
    def test_faces_and_rejections(self):
        model = Solid(2, ((0, 1),))
        cells = list(model.cells())
        radius = F(1, 3)
        facets = [tuple(support_tests(c, model, radius)) for c in cells]
        for h, panel in zip(facets, housing(model, radius), strict=True):
            self.assertGreaterEqual(len(h), 4)
            for v, offset in h:
                self.assertEqual(max(dot(v, p) for p in panel), offset)
        piece = tips(model, radius)
        # Sample the body interior, boundary and exterior. At each center
        # compare a direct membership test against all six displaced tips.
        settings = set(model.canonical([F(1, 3), F(2, 3)]))
        settings.update(c.interior() for c in cells)
        points = {add(p, wiggle) for p in settings for wiggle in
                  ((0, 0, 0),)+tips(model, F(1, 21))}
        seen = [0, 0]
        for p in points:
            direct = any(min(c.slacks(p)) >= 0 for c in cells)
            rigid = all(admitted(facets, add(p, v)) for v in piece)
            self.assertEqual(direct, rigid, p)
            seen[int(direct)] += 1
        self.assertGreater(min(seen), 15)

    def test_outside_endpoint(self):
        model = Solid(1, ((0,),))
        facets = [tuple(support_tests(c, model)) for c in model.cells()]
        # The final vertical tip detects a point beyond the housing's
        # last legal center height.
        last = (model.width, 0, model.height)
        self.assertTrue(all(admitted(facets, add(last, v)) for v in tips(model)))
        outside = (model.width, 0, model.height+F(1, 20))
        self.assertFalse(admitted(facets, add(outside, tips(model)[-1])))

    def test_axis_readings(self):
        model = Solid(5, (tuple(range(5)),))
        paths = [model.canonical([F(1, 4)]*4+[0]), model.canonical([F(1, 5)]*5)]
        for path, target in zip(paths, [(106, 2, 84), (106, 2, 86)]):
            axis_path = [ordinary(model, p) for p in path]
            self.assertEqual(tuple(sum(abs(x-y) for x, y in zip(axis, axis[1:]))
                                   for axis in zip(*axis_path)), target)
        with self.assertRaises(ValueError):
            tips(model, 0)


if __name__ == '__main__':
    unittest.main()
