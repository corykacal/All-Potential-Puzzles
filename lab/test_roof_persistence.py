"""Exact finite-grid checks of the integral calculation in roof_persistence.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
import unittest

if __package__:
    from .roof_gates import Rooms, variation
    from .roof_persistence import contraction_threshold, from_onsets, intervals
else:
    from roof_gates import Rooms, variation
    from roof_persistence import contraction_threshold, from_onsets, intervals


def cell_data(heights, radius):
    """Even coordinate codes index vertices. Odd codes index open edges."""
    return sorted((sum(h for h, x in zip(heights, c) if x % 2),
                   sum(x % 2 for x in c), c)
                  for c in product(range(4*radius+1), repeat=len(heights)))


def boundary(c):
    sign = 1
    for i, x in enumerate(c):
        if x % 2:
            for end in (-1, 1):
                yield c[:i]+(x+end,)+c[i+1:], sign*end
            sign = -sign


def binary_reduction(heights, radius=1):
    """Independent persistence calculation on every cell by binary column reduction."""
    cells = cell_data(heights, radius)
    index = {c: j for j, (_, _, c) in enumerate(cells)}
    pivots, bars = {}, Counter()
    for death, degree, cell in cells:
        column = sum(1 << index[face] for face, _ in boundary(cell))
        while column:
            pivot = column.bit_length()-1
            if pivot in pivots:
                column ^= pivots[pivot]
                continue
            pivots[pivot] = column
            birth, q, _ = cells[pivot]
            if degree != q+1 or birth >= death:
                raise AssertionError('Invalid birth or dimension')
            bars[q, birth, death] += 1
            break
    if 2*len(pivots)+1 != len(cells):
        raise AssertionError('Expected one remaining cycle in the full box')
    return bars


def recover(supports):
    """Input contains only sets of nonzero reduced degrees at integer settings."""
    n = 1+max(set().union(*supports))
    starts = [next(b for b, live in enumerate(supports) if q in live) for q in range(n)]
    end = 1+max(b for b, live in enumerate(supports) if n-1 in live)
    return from_onsets(starts, end).heights


def chain_boundary(chain):
    out = Counter()
    for c, coeff in chain.items():
        for face, sign in boundary(c):
            out[face] += sign*coeff
    return {c: v for c, v in out.items() if v}


def paired_basis(heights, radius):
    """Actual signed chains y and x=boundary(y) in the truncated grid."""
    origin = 2*radius
    for i in range(len(heights)):
        for m in range(-radius, radius+1):
            if not m:
                continue
            direction = 1 if m > 0 else -1
            for c in product(range(4*radius+1), repeat=len(heights)-i-1):
                y = {(origin,)*i+(origin+direction*(2*j+1),)+c: direction
                     for j in range(abs(m))}
                yield y, chain_boundary(y)


def unimodular(columns, size):
    """Integer column elimination using only unit pivots, without division."""
    if len(columns) != size:
        return False
    pivots = {}
    for column in columns:
        col = column.copy()
        while col:
            i = max(col)
            if i not in pivots:
                if abs(col[i]) != 1:
                    return False
                pivots[i] = {j: col[i]*x for j, x in col.items()}
                break
            coeff = col[i]
            for j, x in pivots[i].items():
                col[j] = col.get(j, 0)-coeff*x
                if not col[j]:
                    del col[j]
    return len(pivots) == size


class RoofPersistence(unittest.TestCase):
    def test_all_small_prices(self):
        for n in range(1, 6):
            for h in combinations_with_replacement(range(1, 5), n):
                actual = binary_reduction(h)
                self.assertEqual(actual, intervals(h))
                supports = [{q for q, a, d in actual if a <= b < d}
                            for b in range(sum(h)+2)]
                self.assertEqual(recover(supports), h)
                for b in range(sum(h)):
                    last = max(d for q, a, d in actual if a <= b < d)
                    self.assertEqual(contraction_threshold(h, b), last)

    def test_inverse_design(self):
        game = from_onsets([0, 3, 8], 10)
        self.assertEqual(game.heights, (2, 3, 5))
        self.assertEqual(game.baseline, 864)
        for starts, death in [([0, 3, 5], 6), ([0, 3, 8], 12), ([0], 0), ([1], 3)]:
            with self.assertRaises(ValueError):
                from_onsets(starts, death)

    def test_signed_basis(self):
        for h, r in [((2, 3, 5), 1), ((1, 1, 1, 1), 1), ((2, 5), 3)]:
            cells = cell_data(h, r)
            index = {c: j for j, (_, _, c) in enumerate(cells)}
            columns = [{index[(2*r,)*len(h)]: 1}]
            bars = Counter()
            for y, x in paired_basis(h, r):
                self.assertEqual(chain_boundary(x), {})
                birth = max(cells[index[c]][0] for c in x)
                death = max(cells[index[c]][0] for c in y)
                degree = cells[index[next(iter(x))]][1]
                bars[degree, birth, death] += 1
                for chain in (y, x):
                    columns.append({index[c]: a for c, a in chain.items()})
            self.assertTrue(unimodular(columns, len(cells)))
            self.assertEqual(bars, intervals(h, r))

    def test_components(self):
        # Check each budget against the geometric cell attachment recursion.
        h, r = (1, 2, 2, 4), 2
        bars = binary_reduction(h, r)
        for b in range(sum(h)+2):
            active = [x for x in h if x <= b]
            copies = (2*r+1)**(len(h)-len(active))
            self.assertEqual(1+sum(v for (q, a, d), v in bars.items() if q == 0 and a <= b < d),
                             copies)
            spheres = Counter()
            for i, price in enumerate(active):
                for cost, dim, c in cell_data(active[i+1:], r):
                    if b-price < cost <= b:
                        self.assertGreater(dim, 0)
                        self.assertTrue(all(sum(x for x, v in zip(active[i+1:], f) if v % 2)
                                            <= b-price for f, _ in boundary(c)))
                        spheres[dim] += 2*r
            for j in range(1, len(h)+1):
                self.assertEqual(copies*spheres[j], sum(v for (q, a, d), v in bars.items()
                                                       if q == j and a <= b < d))

    def test_example(self):
        game = Rooms((5, 2, 3))
        self.assertEqual(game.baseline, 864)
        bars = binary_reduction(game.heights)
        self.assertEqual(bars, intervals(game.heights))
        self.assertEqual(bars, {(0, 0, 2): 18, (0, 0, 3): 6, (0, 0, 5): 2,
                                (1, 3, 5): 12, (1, 5, 7): 12, (1, 5, 8): 4,
                                (2, 8, 10): 8})
        self.assertFalse(any(q == 1 and a <= 4 and d > 5 for q, a, d in bars))
        # Peak travel of each direction set on the explicit physical family.
        for point in product((0, Fraction(1, 2), 1), repeat=3):
            axes = tuple(i for i, x in enumerate(point) if x == Fraction(1, 2))
            bill = variation(game.path(point))
            self.assertIn(axes, set(game.faces(bill)))
            self.assertNotIn(axes, set(game.faces(bill-1)))
        with self.assertRaises(ValueError):
            intervals((0, 2, 3))
        with self.assertRaises(ValueError):
            intervals((1, 2, 3), 0)


if __name__ == '__main__':
    unittest.main()
