"""Check the comparison network against actual nested supports."""
from fractions import Fraction as F
from itertools import combinations
import unittest

if __package__:
    from .incidence_limits import colored_rows, diagram, static, limits, stabilize
    from .filtration import chains, compile_board, square, turns
    from .test_face_meters import below, complexes
else:
    from incidence_limits import colored_rows, diagram, static, limits, stabilize
    from filtration import chains, compile_board, square, turns
    from test_face_meters import below, complexes


def sums(model, subset):
    return model.limits([sum(model.gain(i, row) for i in subset) for row in model.groups])


class Incidence(unittest.TestCase):
    def test_static_graphs(self):
        for n in (2, 3, 6, 9):
            model, cap, labels = static(combinations(range(n), 2))
            self.assertEqual((model.n, len(cap)), (n+3*n*(n-1)//2, 6))
            count = 0
            for i, j in combinations(range(model.n), 2):
                a, b = map(set, (labels[i], labels[j]))
                ok = below(sums(model, (i, j)), cap)
                self.assertEqual(ok, a < b or b < a)
                count += ok
            self.assertEqual(count, 4*n*(n-1)//2)

    def test_complexes(self):
        for masks in complexes(3):
            facets = [[i for i in range(3) if m >> i & 1] for m in masks]
            model, cap, labels = static(facets)
            if not labels:
                self.assertFalse(below(sums(model, (0,)), cap))
                continue
            h = max(map(len, facets))
            self.assertEqual(len(cap), limits(h)+2)
            for i, j in combinations(range(model.n), 2):
                a, b = map(set, (labels[i], labels[j]))
                self.assertEqual(below(sums(model, (i, j)), cap), a < b or b < a)
            if h == 3:
                # Every valid maximal triangle of the second subdivision.
                by_size = sorted(range(model.n), key=lambda i: len(labels[i]))
                triangles = [(i, j, k) for i, j, k in combinations(by_size, 3)
                             if set(labels[i]) < set(labels[j]) < set(labels[k])]
                self.assertEqual(len(triangles), 36)
                for face in triangles:
                    self.assertTrue(below(sums(model, face), cap))

    def test_diagrams(self):
        for data in (square(), turns('++'), turns('+-')):
            base = compile_board(data)
            for compact in (False, True):
                model, levels, labels = diagram(data, compact)
                for g, cap in levels.items():
                    expected = set(chains(base, g))
                    for i, a in enumerate(labels):
                        self.assertEqual(below(sums(model, (i,)), cap), a in expected)
                    for i, j in combinations(range(len(labels)), 2):
                        a, b = labels[i], labels[j]
                        ok = ((a[0], b[0]) in expected if compact else
                              a in expected and b in expected and
                              (set(a) < set(b) or set(b) < set(a)))
                        self.assertEqual(below(sums(model, (i, j)), cap), ok)
                    for h, other in levels.items():
                        self.assertEqual(below(g, h), below(cap, other))

    def test_motion(self):
        model, cap, labels = static([[0, 1]])
        for ids in ((0,), (0, 1), (0, 2)):
            weights = [F(i in ids, len(ids)) for i in range(model.n)]
            path = model.canonical(weights)
            self.assertTrue(model.contains_path(path))
            self.assertEqual(model.bill(path), sums(model, ids))
            self.assertEqual(below(model.bill(path), cap), ids != (0, 2))
        with self.assertRaises(ValueError):
            colored_rows([(0, 1)], [1, 1])

    def test_stable_rehousing(self):
        for model, levels in (diagram(square())[:2], diagram(turns('++'), True)[:2]):
            stable, costs, radius = stabilize(model, levels)
            for g, cap in costs.items():
                for a in [(0,), (1,), (0, 2), (0, 1, 2)]:
                    u = [F(i in a, len(a)) for i in range(model.n)]
                    exact = below(sums(model, a), levels[g])
                    bill = stable.bill(stable.canonical(u))
                    for sign in (-1, 1):
                        shifted = tuple(v+sign*r*F(99, 100) for v, r in zip(cap, radius))
                        self.assertEqual(below(bill, shifted), exact)

    def test_all_empty(self):
        model, levels, labels = diagram({'levels': [[[0], []]], 'arrows': []})
        self.assertFalse(labels)
        self.assertFalse(below(sums(model, (0,)), levels[0,]))


if __name__ == '__main__':
    unittest.main()
