"""Finite checks of the station-count constructions in research/boards/station_gap.md."""

from itertools import combinations, combinations_with_replacement, product
import unittest


def cells(m, factors=2):
    """Cells of the colored product of two-spheres, grouped by dimension."""
    for k in range(1, m + 1):
        onto = [w for w in combinations_with_replacement(range(3), k) if len(set(w)) == 3]
        yield [(face, words) for face in combinations(range(m), k)
               for words in product([()] + onto, repeat=factors)]


def restrict(cell, indices):
    face, words = cell

    def cut(w):
        part = tuple(w[j] for j in indices) if w else ()
        return part if len(set(part)) == 3 else ()

    return tuple(face[j] for j in indices), tuple(map(cut, words))


def facets(cell):
    k = len(cell[0])
    for indices in combinations(range(k), k - 1):
        yield restrict(cell, indices)


def rank_mod_two(rows):
    pivots = {}
    for row in rows:
        while row:
            col = row.bit_length() - 1
            if col not in pivots:
                pivots[col] = row
                break
            row ^= pivots[col]
    return len(pivots)


def betti(levels, canonical=lambda cell: cell):
    ranks = [0]
    for lower, upper in zip(levels, levels[1:]):
        ids = {cell: j for j, cell in enumerate(lower)}
        ranks.append(rank_mod_two(sum(1 << ids[canonical(c)] for c in facets(x)) for x in upper))
    ranks.append(0)
    return tuple(len(level) - ranks[i] - ranks[i+1] for i, level in enumerate(levels))


def shuffle_cycle(top):
    """Shuffle reduced sphere chains, retaining all basepoint corrections."""
    for cell in top:
        words = cell[1]
        if all(words) and all(sum(w[i+1] - w[i] for w in words) == 1
                              for i in range(len(cell[0])-1)):
            for active in product((False, True), repeat=len(words)):
                yield cell[0], tuple(w if on else () for w, on in zip(words, active))


def cup(cell, factors):
    return all(restrict(cell, range(2*i, 2*i+3))[1][j] for i, j in enumerate(factors))


class StationGapTests(unittest.TestCase):
    def test_product(self):
        for m in (5, 6):
            levels = list(cells(m))
            self.assertEqual(betti(levels), (1, 0, 2, 0, 1) + (0,)*(m-5))
            for cell in levels[3]:
                for j in (0, 1):
                    self.assertEqual(sum(bool(f[1][j]) for f in facets(cell)) % 2, 0)
            for cell in levels[4]:
                for via in combinations(range(5), 4):
                    for tri in combinations(via, 3):
                        self.assertEqual(restrict(cell, tri), restrict(
                            restrict(cell, via), tuple(via.index(i) for i in tri)))
        self.assertEqual(betti(list(cells(4))), (1, 0, 2, 5))

    def test_intersection_pairing(self):
        levels = list(cells(5))
        self.assertEqual(list(map(len, levels)), [5, 10, 40, 80, 49])
        self.assertEqual(sum((i+1)*len(row) for i, row in enumerate(levels)), 710)
        cycle = list(shuffle_cycle(levels[4]))
        self.assertEqual(len(cycle), 24)
        boundary = set()
        for cell in cycle:
            boundary.symmetric_difference_update(facets(cell))
        self.assertFalse(boundary)
        self.assertEqual([sum(cup(c, pair) for c in cycle) % 2
                          for pair in product(range(2), repeat=2)], [0, 1, 1, 0])

    def test_projective_plane(self):
        def orbit(cell):
            return cell[0], tuple(sorted(cell[1]))

        def parity(cell):
            return sum(map(bool, cell[1])) % 2

        levels = [sorted(set(map(orbit, row))) for row in cells(5)]
        self.assertEqual(list(map(len, levels)), [5, 10, 30, 50, 28])
        self.assertEqual(betti(levels, orbit), (1, 0, 1, 0, 1))
        for cell in levels[3]:
            self.assertEqual(sum(map(parity, facets(cell))) % 2, 0)
        # A top cochain is a coboundary iff adding it to the boundary
        # matrix as a row leaves the rank unchanged.
        rows = {c: 0 for c in levels[3]}
        square = 0
        for j, cell in enumerate(levels[4]):
            for face in facets(cell):
                rows[orbit(face)] ^= 1 << j
            if parity(restrict(cell, (0, 1, 2))) and parity(restrict(cell, (2, 3, 4))):
                square |= 1 << j
        self.assertEqual(rank_mod_two([*rows.values(), square]), rank_mod_two(rows.values())+1)

    def test_three_spheres(self):
        cycle = list(shuffle_cycle(list(cells(7, 3))[6]))
        self.assertEqual(len(cycle), 720)
        boundary = set()
        for cell in cycle:
            boundary.symmetric_difference_update(facets(cell))
        self.assertFalse(boundary)
        for word in product(range(3), repeat=3):
            self.assertEqual(sum(cup(c, word) for c in cycle), int(len(set(word)) == 3))


if __name__ == "__main__":
    unittest.main()
