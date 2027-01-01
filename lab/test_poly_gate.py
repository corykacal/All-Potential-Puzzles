"""Independent checks on exact polytope-gate prices, contacts and setting maps."""
from fractions import Fraction as Q
from itertools import combinations, product
import json
import unittest

if __package__:
    from .poly_gate import at_budget, compile_board, encode, segment, to_chain, to_poly
else:
    from poly_gate import at_budget, compile_board, encode, segment, to_chain, to_poly


def costs(point, rows):
    return tuple(sum(x*r[j] for x, r in zip(point, rows)) for j in range(len(rows[0])))


def carriers(board, point):
    return {i for i, cell in enumerate(board['source']['cells'])
            if all(sum(a*z for a, z in zip(row[:-1], point)) <= row[-1] for row in cell)}


def tagged(board, label):
    return {c['vertex'] for c in board['controls'] if c['face'] == label}


def crossing():
    # A descending diagonal, part of the ascending diagonal and a closed square.
    return dict(segment(), cells=[[[1, 1, 1], [-1, -1, -1]],
                                  [[1, -1, 0], [-1, 1, 0], [-3, 0, -1]],
                                  [[2, 0, 1], [0, -2, -1]]])


class PolyGateTest(unittest.TestCase):
    def check_section(self, board, z):
        y = to_chain(board, z)
        self.assertEqual(sum(y), 1)
        self.assertGreaterEqual(min(y), 0)
        self.assertEqual(to_poly(board, y), z)
        self.assertEqual(costs(z, board['source']['prices']),
                         costs(y, [c['prices'] for c in board['controls']]))
        tags = [set(c['face']) for w, c in zip(y, board['controls']) if w]
        self.assertTrue(all(t <= u for t, u in combinations(tags, 2)))
        self.assertTrue(all(carriers(board, z) <= t for t in tags))

    def test_midpoint_without_affordable_vertices(self):
        model = compile_board(segment())
        self.assertEqual(model['allowed_pairs'], [(0, 1)])
        self.assertEqual(model['minimum'], (1, 1))
        self.assertEqual([c['prices'] for c in model['controls']], [(1, 3), (3, 1)])
        self.assertEqual(at_budget(model, (14, 14))['feasible'], [])
        self.assertEqual(at_budget(model, (16, 16))['feasible'],
                         [{'face': (0,), 'witness': (Q(1, 2),)*2}])
        self.assertEqual(to_chain(model, (Q(1, 2),)*2), (Q(1, 2),)*2)
        self.assertFalse(at_budget(model, (22, 22))['in_path_window'])
        self.assertTrue(at_budget(model, (100, '219/10'))['in_path_window'])
        for i in range(21):
            x = Q(i, 20)
            self.check_section(model, (x, 1-x))

    def test_tradeoff_boundary(self):
        model = compile_board(segment())
        # At z=(x,1-x) the exact total requirements are 14+4x,18-4x.
        levels = [Q(139, 10), 14, Q(101, 7), 15, 16, Q(123, 7), 18, 25]
        for u, v in product(levels, repeat=2):
            found = at_budget(model, (u, v))['feasible']
            self.assertEqual(bool(found), u >= 14 and v >= 14 and u+v >= 32)
            if found:
                x, y = found[0]['witness']
                self.assertEqual(x+y, 1)
                self.assertLessEqual(14+4*x, u)
                self.assertLessEqual(18-4*x, v)

    def test_triple_contact(self):
        model = compile_board(crossing())
        p = (Q(1, 2), Q(1, 2))
        self.assertEqual(tagged(model, (0, 1)), {p})
        self.assertEqual(tagged(model, (1, 2)), {p})
        self.assertEqual(tagged(model, (0, 1, 2)), {p})
        self.assertEqual(tagged(model, (0, 2)), {p, (0, 1)})
        self.assertEqual(len(at_budget(model, [16, 16])['feasible']), 7)
        self.assertEqual(sum(w > 0 for w in to_chain(model, p)), 1)
        self.assertEqual(to_chain(model, p)[-1], 1)
        for x, y in product([Q(i, 6) for i in range(7)], repeat=2):
            if x+y == 1 or x == y >= Q(1, 3) or x <= Q(1, 2) <= y:
                self.check_section(model, (x, y))
            else:
                with self.assertRaises(ValueError):
                    to_chain(model, (x, y))
        for i, j in combinations(range(len(model['controls'])), 2):
            weights = [Q(int(k in (i, j)), 2) for k in range(len(model['controls']))]
            a, b = (set(model['controls'][k]['face']) for k in (i, j))
            if a <= b or b <= a:
                self.assertTrue(a & b <= carriers(model, to_poly(model, weights)))
            else:
                with self.assertRaises(ValueError):
                    to_poly(model, weights)

    def test_nonvertex_in_a_flat_cell(self):
        # A 2D simplex in a 3D box, cut by the plane x=1/3.
        simplex = [[1, 1, 1, 1], [-1, -1, -1, -1]]
        model = compile_board({'outer': [1, 1, 1], 'rail_price': ['2/3'],
                               'prices': [[1], ['1/3'], [2]],
                               'cells': [simplex, [[3, 0, 0, 1], [-3, 0, 0, -1]]]})
        self.assertEqual(tagged(model, (0,)), {(0, 0, 1), (0, 1, 0), (1, 0, 0)})
        self.assertEqual(tagged(model, (0, 1)), {(Q(1, 3), 0, Q(2, 3)), (Q(1, 3), Q(2, 3), 0)})
        for z in [(Q(1, 3),)*3, (Q(1, 7), Q(2, 7), Q(4, 7)), (Q(1, 3), Q(1, 5), Q(4, 5))]:
            self.check_section(model, z)
        self.assertEqual(compile_board(json.loads(json.dumps(model, default=encode))['source']), model)

    def test_disjoint_repeated_and_empty(self):
        model = compile_board({'outer': [2, 0], 'rail_price': [1], 'prices': [[2], [3]],
                               'cells': [[[-2, 0, -1], [1, 0, 1]]]*2 +
                                        [[[-1, 0, '-4/3']], [[-1, 0, -4]]]})
        self.assertEqual(len(model['controls']), 8)
        self.assertFalse(tagged(model, (0, 2)))
        self.assertFalse(tagged(model, (3,)))
        self.assertEqual(tagged(model, (0, 1)), {(Q(1, 2), 0), (1, 0)})
        self.check_section(model, (Q(5, 6), 0))
        self.check_section(model, (Q(3, 2), 0))

    def test_invalid(self):
        for changes in [{'cells': []}, {'cells': [[[1, 1, 1]]]}, {'cells': [[[-1, 0, -2]]]},
                        {'cells': [[[-1, -1]]]}, {'prices': [[-1, 1], [1, 1]]},
                        {'outer': [1.0, 1]}, {'rail_price': [1, 0]}]:
            with self.assertRaises(ValueError):
                compile_board(dict(segment(), **changes))
        model = compile_board(segment())
        for y in [(0, 0), (2, -1), (1, 1), (1,)]:
            with self.assertRaises(ValueError):
                to_poly(model, y)


if __name__ == '__main__':
    unittest.main()
