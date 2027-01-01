"""Enumerate all labeled ground-set complexes through four points."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
import unittest

if __package__:
    from .face_meters import universal, budgets, graded, symmetric_chains
    from .filtration import square, turns, chains, compile_board
    from .projection_surface import diagram
else:
    from face_meters import universal, budgets, graded, symmetric_chains
    from filtration import square, turns, chains, compile_board
    from projection_surface import diagram


def below(a, b):
    return all(x <= y for x, y in zip(a, b, strict=True))


def complexes(n):
    antichains = [()]
    for f in range(1, 2**n):
        antichains += [c+(f,) for c in antichains if all(q & f != q for q in c)]
    return antichains


class FaceMeters(unittest.TestCase):
    def test_all_complexes(self):
        for n, size in enumerate((2, 5, 19, 167), start=1):
            solid = universal(n)
            bills = {}
            for mask in range(1, 2**n):
                u = [F((mask >> i) & 1, mask.bit_count()) for i in range(n)]
                path = solid.canonical(u)
                bills[mask] = solid.bill(path)
                if mask in (1, 2**n-1):
                    self.assertTrue(solid.contains_path(path))
            cases = {}
            for facets in complexes(n):
                costs = budgets(solid, facets)
                expected = frozenset(m for m in bills if any(m & f == m for f in facets))
                actual = frozenset(m for m, bill in bills.items() if below(bill, costs))
                self.assertEqual(expected, actual)
                cases[expected] = costs
            self.assertEqual(len(cases), size)
            for a, x in cases.items():
                for b, y in cases.items():
                    self.assertEqual(a <= b, below(x, y))

    def test_chains(self):
        for n in range(1, 11):
            family = symmetric_chains(n)
            self.assertEqual(len(family), comb(n, n//2))
            self.assertEqual(sorted(x for c in family for x in c), list(range(2**n)))
            for c in family:
                self.assertEqual(c[0].bit_count()+c[-1].bit_count(), n)
                self.assertTrue(all(x & y == x for x, y in zip(c, c[1:])))

    def test_graded(self):
        for data in (square(), turns('++'), turns('+-')):
            base = compile_board(data)
            model, caps = graded(data)
            for g, limit in caps.items():
                expected = set(chains(base, g))
                for m in (1, 2):
                    for ids in combinations(range(model.n), m):
                        costs = model.limits([sum(model.gain(i, row) for i in ids)
                                              for row in model.groups])
                        self.assertEqual(below(costs, limit), ids in expected)
                for h, other in caps.items():
                    self.assertEqual(below(g, h), below(limit, other))
                if expected:
                    face = max(expected, key=len)
                    u = [F(int(i in face), len(face)) for i in range(model.n)]
                    self.assertTrue(below(model.bill(model.canonical(u)), limit))

    def test_single_pass_facets(self):
        solid = universal(2)
        self.assertEqual(budgets(solid, [3]), budgets(solid, iter([3])))
        self.assertNotEqual(budgets(solid, []), budgets(solid, iter([3])))

    def test_empty(self):
        data = {'levels': [[[0], []], [[1], []]], 'arrows': []}
        for constructor in (diagram, graded):
            model, caps = constructor(data)
            for limit in caps.values():
                self.assertFalse(below(model.bill(model.canonical([1])), limit))
        _, caps = graded(data)
        self.assertLess(caps[0,], caps[1,])
        with self.assertRaises(ValueError):
            budgets(universal(2), [4])


if __name__ == '__main__':
    unittest.main()
