"""Compare the actual cube intersection nerve with the specified order complexes."""
from fractions import Fraction as Q
from itertools import combinations, product
import unittest

if __package__:
    from . import box_gate, cube_diagram, filtration, fork_gap
else:
    import box_gate, cube_diagram, filtration, fork_gap


class Cubes(unittest.TestCase):
    def check(self, data):
        ref = filtration.compile_board(data)
        board = box_gate.compile_board(cube_diagram.cubes(data))
        boxes = board['source']['boxes']
        side, = {b-a for lo, hi in boxes for a, b in zip(lo, hi)}
        self.assertEqual(len(boxes), len(ref['controls']))
        self.assertEqual(list(board['rail_price']), ref['rail_price'])
        self.assertTrue(all(p > 0 for row in board['source']['prices'] for p in row))
        expected = set(ref['allowed_pairs'])
        for i, j in combinations(range(len(boxes)), 2):
            gap = max(max(a, c)-min(b, d) for a, b, c, d in zip(*boxes[i], *boxes[j]))
            if (i, j) in expected:
                self.assertLessEqual(gap, -side/4)
            else:
                self.assertGreaterEqual(gap, side/2)
        for row in board['controls']:
            final = ref['controls'][max(row['face'])]['grade']
            for price, grade in zip(row['prices'], final):
                self.assertTrue(grade+Q(1, 2) <= price < grade+Q(3, 4))
        for g in product(*(range(m+1) for m in ref['max_grade'])):
            budget = [3*p+2*(1+b) for p, b in zip(ref['rail_price'], g)]
            check = box_gate.at_budget(board, budget)
            self.assertTrue(check['in_path_window'])
            self.assertEqual(set(check['nerve_faces']), set(filtration.chains(ref, g)))

    def test_mergers_and_laps(self):
        for data in (filtration.square(), filtration.turns('++'), filtration.turns('+-')):
            self.check(data)

    def test_empty_and_skipped(self):
        self.check({'levels': [[[0], []], [[2], [[0, 1]]], [[5], [[0]]]],
                    'arrows': [[[2], [5], [0, 0]]]})

    def test_reference_solution(self):
        self.check(fork_gap.instance())
        self.check(fork_gap.instance(pointed=True))


if __name__ == '__main__':
    unittest.main()
