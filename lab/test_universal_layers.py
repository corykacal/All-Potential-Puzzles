"""Exact checks for four orders on the top two ranks of a double subdivision."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import lcm
import unittest

if __package__:
    from .incidence_limits import faces, stabilize, static
    from .universal_layers import layers
    from .loop_space import attach, presentation
else:
    from incidence_limits import faces, stabilize, static
    from universal_layers import layers
    from loop_space import attach, presentation


def verify(model, labels):
    """Check all pairs and every saturated chain ending at each label."""
    tests = []
    for r in model.groups:
        den = lcm(*(w.denominator for w in r.values()))
        w = [int(den*r.get(i, 0)) for i in range(model.n)]
        if min(w) < 0 or max(w) > den:
            raise AssertionError('Charge outside the unit interval')
        tests.append((den, w))
    nodes = list(map(frozenset, labels))
    for i, j in combinations(range(model.n), 2):
        passes = all(w[i]+w[j] <= d for d, w in tests)
        if passes != (nodes[i] < nodes[j] or nodes[j] < nodes[i]):
            raise AssertionError((labels[i], labels[j], passes))
    index = {s: i for i, s in enumerate(nodes)}
    for s in nodes:
        for order in permutations(s):
            chain = [index[frozenset(order[:k])] for k in range(1, len(order)+1)]
            if any(sum(w[i] for i in chain) > d for d, w in tests):
                raise AssertionError(chain)


class LayerTests(unittest.TestCase):
    def test_seven_vertices(self):
        facets = tuple(combinations(range(7), 3))
        for options, count, cells, den in (({}, 11, 22164, 2**38-3),
                                           ({'quadratic': True}, 13, 23454, 1583),
                                           ({'separate': True}, 15, 25202, 111)):
            model, cap, labels = layers(facets, **options)
            self.assertEqual(model.n, 525)
            stable, _, radii = stabilize(model, {(): cap})
            self.assertEqual(len(radii), count)
            self.assertEqual(min(radii), F(1, den))
            self.assertEqual(sum(1 for _ in stable.cells()), cells)
            verify(model, labels)

    def test_nonpure(self):
        for h in range(2, 5):
            facets = [tuple(range(h)), tuple(range(1, h+1)), (h+2,), tuple(range(h+3, 2*h+2))]
            model, _, labels = layers(facets)
            self.assertEqual(len(model.groups), 2*h*(h-2)+4)
            verify(model, labels)
            if h == 3:
                model, _, labels = layers(facets, separate=True)
                verify(model, labels)

    def test_quadratic(self):
        for facets in ([(0, 1, 2), (4,), (5, 6)], [(3, 7, 15), (7, 15, 100)]):
            model, cap, labels = layers(facets, quadratic=True)
            verify(model, labels)
            _, _, radii = stabilize(model, {(): cap})
            self.assertEqual(len(radii), 13)
            self.assertGreaterEqual(min(radii), F(1, (len(faces(facets))+2)**2))

    def test_loop_api(self):
        for count, strategy in [(11, 'compact'), (13, 'quadratic'), (15, 'separate')]:
            kit = presentation(2, [(1, 2, -1, -2)], strategy=strategy)
            self.assertEqual(len(kit.radius), count)
            self.assertEqual(len(kit.loop([1, 2, -1, -2])), 49)
            for n in (0, 1):
                self.assertLessEqual(len(presentation(n, [], strategy=strategy).radius), 5)
        with self.assertRaises(ValueError):
            presentation(2, [], strategy='invalid')

    def test_commutator(self):
        faces = attach([(), ()], [((), (1, 2, -1, -2))])
        old = static(faces)[2]
        for options, count, cells, den in (({}, 11, 27204, 2**57-3),
                                           ({'quadratic': True}, 13, 28900, 4069),
                                           ({'separate': True}, 15, 31218, 179)):
            model, caps, labels = layers(faces, **options)
            self.assertEqual(labels, old)
            verify(model, labels)
            stable, adjusted, radii = stabilize(model, {(): caps})
            self.assertEqual(len(radii), count)
            self.assertEqual(min(radii), F(1, den))
            self.assertEqual(sum(1 for _ in stable.cells()), cells)
            # Full legal supports, every nonincidence and every repeated rank
            # were checked above. Also replay a specific activated triangle.
            top = next(s for s in labels if len(s) == 3)
            active = {labels.index(top[:j]) for j in (1, 2, 3)}
            path = stable.canonical([F(int(i in active), 3) for i in range(model.n)])
            for cost, cap, gap in zip(stable.bill(path), adjusted[()], radii, strict=True):
                self.assertLessEqual(cost+gap, cap)


if __name__ == '__main__':
    unittest.main()
