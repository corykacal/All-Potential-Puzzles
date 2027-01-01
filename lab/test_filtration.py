"""Check the compiler from the published incompatibilities and prices."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
import unittest

if __package__:
    from .filtration import chains, compile_board, parse, square, turns
else:
    from filtration import chains, compile_board, parse, square, turns


def ring(n):
    order = []
    for i in range(n):
        order.extend([(i,), tuple(sorted((i, (i+1) % n)))])
    return order


def observed_degree(board, laps):
    """Read the map induced by going once round the low-price core.

    Assign a cyclic target index using high-price neighbors alone.
    Check that the signed displacement vanishes on every triangle.
    """
    rows = board['controls']
    upper = {i: ring(3).index(x['face']) for i, x in enumerate(rows)
             if x['grade'] == (1,)}
    low = {x['face']: i for i, x in enumerate(rows) if x['grade'] == (0,)}
    index = dict(upper)
    for f, i in low.items():
        (index[i],) = [upper[j] for a, j in board['allowed_pairs']
                       if a == i and j in upper and len(rows[j]['face']) == len(f)]

    def step(i, j):
        x = (index[j] - index[i] + 3) % 6 - 3
        if abs(x) > 1:
            raise AssertionError('Not an edge in the high-price core')
        return x

    for face in chains(board, (1,)):
        if len(face) == 3:
            i, j, k = face
            if step(i, j) + step(j, k) != step(i, k):
                raise AssertionError('A triangle changes the signed sum')
    walk = [low[f] for f in ring(3*laps)]
    return Q(sum(step(i, j) for i, j in zip(walk, walk[1:]+walk[:1])), 6)


def components(board, cutoff):
    cells = list(chains(board, cutoff))
    blocks = [{v} for v, in (f for f in cells if len(f) == 1)]
    for e in cells:
        if len(e) == 2:
            merged = set().union(*(b for b in blocks if set(e) & b))
            blocks = [b for b in blocks if not b & merged] + [merged]
    return {frozenset(v for v in b if v < 4) for b in blocks}


class Compiled(unittest.TestCase):
    def test_same_reports_different_winding(self):
        for r in range(1, 6):
            first = None
            for word in product('+-', repeat=r):
                board = compile_board(turns(''.join(word)))
                rows = board['controls']
                by_id = Counter()
                totals = Counter()
                for f in chains(board, (1,)):
                    grades = tuple(rows[i]['grade'][0] for i in f)
                    totals[len(f)] += 1
                    for i in f:
                        by_id[i, grades] += 1
                self.assertEqual(totals, {1: 6*r+6, 2: 18*r+6, 3: 12*r})
                if first is None:
                    first = by_id
                self.assertEqual(first, by_id)
                self.assertEqual(observed_degree(board, r), word.count('+')-word.count('-'))

    def test_two_allowances(self):
        b = compile_board(square())
        self.assertEqual(components(b, (0, 0)), {frozenset([i]) for i in range(4)})
        self.assertEqual(components(b, (1, 0)), {frozenset([0, 2]), frozenset([1, 3])})
        self.assertEqual(components(b, (0, 1)), {frozenset([0, 1]), frozenset([2, 3])})
        self.assertEqual(components(b, (1, 1)), {frozenset(range(4))})

    def test_reject_incoherent_inputs(self):
        data = square()
        data['levels'][-1][1].append([1])
        data['arrows'][-1][-1] = [0, 1]
        with self.assertRaisesRegex(ValueError, 'commute'):
            parse(data)
        data = turns('++')
        data['levels'][1][1] = [[0], [1], [2]]
        with self.assertRaisesRegex(ValueError, 'nonsimplicial'):
            parse(data)
        data = turns('-')
        data['arrows'] = []
        with self.assertRaisesRegex(ValueError, 'Missing'):
            parse(data)

    def test_exact_grid_slices(self):
        b = compile_board(square())
        rows = b['controls']
        # All quarter-grid points over every chain, including fractional
        # combinations of controls from different grades.
        for cutoff in product(range(2), repeat=2):
            for f in chains(b, (1, 1)):
                for sample in combinations_with_replacement(f, 4):
                    costs = tuple(Q(sum(rows[i]['prices'][k] for i in sample), 4)
                                  for k in range(2))
                    if any(c > 1+g for c, g in zip(costs, cutoff)):
                        continue
                    kept = [i for i in sample if all(x <= y for x, y in
                                                    zip(rows[i]['grade'], cutoff))]
                    self.assertTrue(kept)
                    for k in range(2):
                        self.assertLessEqual(Q(sum(rows[i]['prices'][k] for i in kept),
                                               len(kept)), costs[k])

    def test_general_map_and_empty_level(self):
        data = {'levels': [[[0], []], [[1], [[0, 1, 2]]], [[2], [[0, 1]]], [[3], [[0]]]],
                'arrows': [[[1], [2], [0, 1, 0]], [[2], [3], [0, 0]]]}
        levels, arrows = parse(data)
        self.assertEqual(arrows[(1,), (3,)], (0, 0, 0))
        self.assertFalse(list(chains(compile_board(data), (0,))))
        self.assertEqual(len(levels[(1,)]), 7)


if __name__ == '__main__':
    unittest.main()
