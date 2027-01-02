"""Finite checks for research/boards/square_stations.md. Runs in a few seconds.

Colored cells of the suspended projective space. A cell on a set F of stations is
the base cell, or splits the ordered list F into a first part of p >= 2 stations
carrying p-1 bits that are not all zero, and a nonempty second part at the tip.
"""

from fractions import Fraction
from itertools import combinations, product
import random
import unittest

BASE = None


def restrict(cell, keep):
    """Keep the listed positions of a cell."""
    face, word = cell
    part = tuple(face[j] for j in keep)
    if word is BASE:
        return part, BASE
    p = len(word) + 1
    low = [j for j in keep if j < p]
    bits = tuple(sum(word[a:b]) % 2 for a, b in zip(low, low[1:]))
    return part, bits if any(bits) and len(low) < len(keep) else BASE


def drop(cell, j):
    return restrict(cell, [i for i in range(len(cell[0])) if i != j])


def colored(m, n):
    """Cells of the m-colored model of the suspension of RP^n, by dimension.

    The simplicial set keeps the bit words with at most n ones."""
    levels = []
    for k in range(1, m + 1):
        words = [BASE] + [w for p in range(2, k) for w in product((0, 1), repeat=p - 1)
                          if 0 < sum(w) <= n]
        levels.append([(f, w) for f in combinations(range(m), k) for w in words])
    return levels


def boundary(lower, upper):
    """Rows of the boundary matrix, one per upper cell."""
    ids = {c: i for i, c in enumerate(lower)}
    rows = []
    for c in upper:
        row = [0] * len(lower)
        for j in range(len(c[0])):
            row[ids[drop(c, j)]] += (-1) ** j
        rows.append(row)
    return rows


def eliminate(rows, prime=None):
    """Rank and a basis of row relations over the rationals or a prime field."""
    conv = (lambda x: x % prime) if prime else Fraction
    inv = (lambda x: pow(x, -1, prime)) if prime else (lambda x: 1 / x)
    size, pivots, relations = len(rows), {}, []
    for i, row in enumerate(rows):
        left = [conv(x) for x in row]
        right = [conv(int(i == j)) for j in range(size)]
        for col, (pl, pr) in pivots.items():
            f = left[col]
            if f:
                left = [conv(a - f * b) for a, b in zip(left, pl)]
                right = [conv(a - f * b) for a, b in zip(right, pr)]
        col = next((c for c, x in enumerate(left) if x), None)
        if col is None:
            relations.append(right)
        else:
            f = inv(left[col])
            pivots[col] = [conv(f * x) for x in left], [conv(f * x) for x in right]
    return len(pivots), relations


def betti(levels, prime=None):
    ranks = [0] + [eliminate(boundary(a, b), prime)[0] for a, b in zip(levels, levels[1:])] + [0]
    return tuple(len(c) - ranks[i] - ranks[i + 1] for i, c in enumerate(levels))


def coboundary(u, cell):
    return sum((-1) ** j * u(drop(cell, j)) for j in range(len(cell[0])))


def cup(u, p, v, cell):
    k = len(cell[0])
    return u(restrict(cell, range(p + 1))) * v(restrict(cell, range(p, k)))


def cup_one(u, p, v, q, cell):
    k = len(cell[0])
    return sum((-1) ** ((p - i) * (q + 1))
               * u(restrict(cell, [*range(i + 1), *range(i + q, k)]))
               * v(restrict(cell, range(i, i + q + 1))) for i in range(p))


def pontryagin(u, cell):
    """Cochain u cup u plus u cup-one du for an integral lift u of a mod-two class."""
    return cup(u, 2, u, cell) + cup_one(u, 2, lambda c: coboundary(u, c), 3, cell)


def generator(cell):
    return int(cell[1] == (1,))


class SquareStationTests(unittest.TestCase):
    def test_restrictions_compose(self):
        for cell in colored(5, 3)[4]:
            for via in combinations(range(5), 4):
                for tri in combinations(range(4), 3):
                    self.assertEqual(restrict(restrict(cell, via), tri),
                                     restrict(cell, [via[i] for i in tri]))

    def test_five_station_model(self):
        levels = colored(5, 3)
        self.assertEqual([len(c) for c in levels], [5, 10, 20, 25, 12])
        self.assertEqual(sum((d + 1) * len(c) for d, c in enumerate(levels)), 245)
        self.assertEqual(betti(levels), (1, 0, 0, 0, 1))
        self.assertEqual(betti(levels, 2), (1, 0, 1, 1, 1))
        self.assertEqual(betti(levels, 3), (1, 0, 0, 0, 1))

    def test_nonzero_pontryagin_square(self):
        levels = colored(5, 3)
        rows = boundary(levels[3], levels[4])
        relations = eliminate(rows)[1]
        self.assertEqual(len(relations), 1)
        scale = 1
        while any((scale * x).denominator > 1 for x in relations[0]):
            scale += 1
        cycle = [int(scale * x) for x in relations[0]]
        self.assertIn(1, map(abs, cycle))
        self.assertTrue(all(coboundary(generator, c) % 2 == 0 for c in levels[3]))
        value = sum(z * pontryagin(generator, c) for z, c in zip(cycle, levels[4]))
        self.assertEqual(value % 4, 2)
        self.assertEqual(sum(z * cup(generator, 2, generator, c)
                             for z, c in zip(cycle, levels[4])) % 2, 0)
        rng = random.Random(4)
        for _ in range(50):  # other integral lifts of the same class give the same value
            edge = {c: rng.randrange(-3, 4) for c in levels[1]}
            even = {c: 2 * rng.randrange(-3, 4) for c in levels[2]}
            lift = lambda c: generator(c) + even[c] + coboundary(edge.__getitem__, c)
            self.assertEqual(sum(z * pontryagin(lift, c)
                                 for z, c in zip(cycle, levels[4])) % 4, 2)

    def test_six_station_model(self):
        levels = colored(6, 4)
        self.assertEqual(betti(levels, 2), (1, 0, 1, 1, 1, 1))
        relations = eliminate(boundary(levels[4], levels[5]), 2)[1]
        self.assertEqual(len(relations), 1)
        bock = lambda c: coboundary(generator, c) // 2
        self.assertEqual(sum(z * cup_one(bock, 3, bock, 3, c)
                             for z, c in zip(relations[0], levels[5])) % 2, 1)

    def test_lens_spaces(self):
        """On the suspended cycle of bars [1|i|1] the value is m modulo 2m."""
        for m in range(2, 13):
            def value(word):
                return word[0] % m if len(word) == 1 else None
            total = 0
            for i in range(m):
                w = (1, i, 1)
                # u cup-one du on a suspended bar equals u cup du on the bar
                total += value(w[:1]) * (value(w[1:2]) - value((w[1] + w[2],)) + value(w[2:]))
            self.assertEqual(total, m)


if __name__ == "__main__":
    unittest.main()
