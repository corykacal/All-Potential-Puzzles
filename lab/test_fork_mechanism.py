"""Read exact components off the continuous sill profile and replay every map."""
from fractions import Fraction
from itertools import pairwise, permutations, product
import unittest

if __package__:
    from .fork_mechanism import fork, synthesize
    from .fork_gap import PLANE, cube, states, instance
    from .filtration import parse, square
else:
    from fork_mechanism import fork, synthesize
    from fork_gap import PLANE, cube, states, instance
    from filtration import parse, square


def sections(model, grade):
    """Intersect each linear segment with all sill inequalities exactly."""
    spans = []
    for i, (a, b) in enumerate(pairwise(model['heights'])):
        lo, hi = 0, 1
        for x, y, t in zip(a, b, grade, strict=True):
            if y > x:
                hi = min(hi, Fraction(t-x, y-x))
            elif y < x:
                lo = max(lo, Fraction(t-x, y-x))
            elif x > t:
                hi = -1
        if lo <= hi:
            if spans and spans[-1][1] == i+lo:
                spans[-1][1] = i+hi
            else:
                spans.append([i+lo, i+hi])
    return spans


def blocks(model, grade):
    return [tuple(x for i, x in enumerate(model['landmarks']) if a <= 2*i <= b)
            for a, b in sections(model, grade)]


class SillTest(unittest.TestCase):
    def test_components_and_transfers(self):
        for pointed, grades in [(False, cube()), (True, PLANE)]:
            model = fork(pointed)
            _, arrows = parse(instance(pointed))
            rows = {}
            for name, g in grades.items():
                labels = [a+t for a, t in states(name)] + (['*'] if pointed else [])
                row = blocks(model, g)
                self.assertEqual(len(row), len(labels))
                self.assertTrue(all(sum(x in part for x in labels) == 1 for part in row))
                rows[g] = [next(part for part in row if x in part) for x in labels]
            for (g, h), image in arrows.items():
                for i, j in enumerate(image):
                    self.assertLessEqual(set(rows[g][i]), set(rows[h][j]))
            self.assertEqual(synthesize(model['landmarks'], rows)['heights'], model['heights'])

    def test_wrong_ridge(self):
        model = fork(True)
        model['heights'][17] = (13, 13)
        self.assertEqual(len(blocks(model, PLANE['T'])), 5)
        for name in ['lT', 'rT']:
            self.assertEqual(len(blocks(model, PLANE[name])), 4)
            self.assertEqual(len(blocks(fork(True), PLANE[name])), 3)

    def test_off_grid(self):
        model = fork()
        self.assertEqual(sections(model, (2, Fraction(1, 2), 0)),
                         [[0, 0], [2, Fraction(5, 2)], [Fraction(7, 2), 4]])

    def test_margin_and_equality_failure(self):
        for pointed, grades in [(False, cube()), (True, PLANE)]:
            model = fork(pointed)
            price = model['rail_price']
            for phase in (-1, 1):
                changed = dict(model)
                changed['heights'] = [tuple(max(0, min(price, x + phase*(-1)**(i+j)*Fraction(1, 4)))
                                             for j, x in enumerate(row))
                                      for i, row in enumerate(model['heights'])]
                for g in grades.values():
                    for signs in product((-1, 1), repeat=len(g)):
                        b = [x+Fraction(4+s, 8) for x, s in zip(g, signs)]
                        self.assertEqual(blocks(changed, b), blocks(model, g))
        model = fork()
        model['heights'][3] = (2, Fraction(1, 2), 0)
        self.assertEqual(len(blocks(model, (Fraction(5, 2), Fraction(1, 2), Fraction(1, 2)))), 2)

    def test_square(self):
        levels, arrows = parse(square())
        table = {}
        for g in levels:
            groups = {}
            for i, j in enumerate(arrows[(0, 0), g]):
                groups.setdefault(j, []).append(i)
            table[g] = list(groups.values())
        for order in permutations(range(4)):
            with self.assertRaisesRegex(ValueError, 'consecutive'):
                synthesize(order, table)

    def test_split_threshold(self):
        table = {g: ['ab'] if any(g) else ['a', 'b'] for g in product(range(2), repeat=2)}
        with self.assertRaisesRegex(ValueError, 'threshold'):
            synthesize('ab', table)


if __name__ == '__main__':
    unittest.main()
