"""Independent price, intersection and map tests for the box gate."""
from fractions import Fraction as Q
from itertools import combinations, pairwise, product
import json
import unittest

if __package__:
    from .box_gate import at_budget, compile_board, encode, ring, to_box, to_chain
else:
    from box_gate import at_budget, compile_board, encode, ring, to_box, to_chain


def price(point, rows):
    return tuple(sum(point[i]*rows[i][j] for i in range(len(point))) for j in range(len(rows[0])))


def travel(path, rows):
    return tuple(sum(c) for c in zip(*(price([abs(a-b) for a, b in zip(start, end)], rows)
                                       for start, end in pairwise(path))))


def contains(box, point):
    return all(a <= z <= b for a, z, b in zip(box[0], point, box[1], strict=True))


def subsets(ids):
    ids = tuple(ids)
    return (s for n in range(1, len(ids)+1) for s in combinations(ids, n))


def from_knots(data, budget):
    """Search endpoint grid for affordable witnesses, with no intersection routine."""
    faces = set()
    dims = range(len(data['outer']))
    grid = [{end[k] for box in data['boxes'] for end in box} for k in dims]
    for z in product(*grid):
        cost = price(z, data['prices'])
        if all(3*p+2*c <= b for p, c, b in zip(data['rail_price'], cost, budget)):
            faces.update(subsets(i for i, box in enumerate(data['boxes']) if contains(box, z)))
    return faces


class BoxGateTest(unittest.TestCase):
    def test_ring_costs_and_inclusions(self):
        data = ring()
        model = compile_board(data)
        self.assertEqual(model['minimum'], (3, 3))
        self.assertEqual(model['strict_cutoffs'], (41, 41))
        self.assertEqual(len(model['controls']), 8)
        controls = model['controls']
        expected = [(3, 3), (7, 5), (5, 7), (3, 3), (7, 5), (3, 3), (9, 9), (5, 7)]
        self.assertEqual([c['prices'] for c in controls], expected)
        for c in controls:
            self.assertEqual(price(c['corner'], data['prices']), c['prices'])
            for i in c['face']:
                self.assertTrue(contains(data['boxes'][i], c['corner']))
        grid = [0, 27, Q(83, 3), 31, 35, Q(77, 2), 39, Q(122, 3), 41, 100]
        rows = {}
        for budget in product(grid, repeat=2):
            row = rows[budget] = at_budget(model, budget)
            self.assertEqual(set(row['nerve_faces']), from_knots(data, budget))
            self.assertEqual(row['in_path_window'], min(budget) < 41)
            self.assertEqual(row['nerve_faces'], [controls[i]['face'] for i in row['active_ids']])
            expected = [(i, j) for i, j in combinations(row['active_ids'], 2)
                        if set(controls[i]['face']) < set(controls[j]['face'])]
            self.assertEqual(row['core_pairs'], expected)
        for t in grid:
            for a, b in pairwise(grid):
                for u, v in [((t, a), (t, b)), ((a, t), (b, t))]:
                    self.assertLessEqual(set(rows[u]['active_ids']), set(rows[v]['active_ids']))
                    self.assertLessEqual(set(rows[u]['core_pairs']), set(rows[v]['core_pairs']))

    def test_ring_topology(self):
        model = compile_board(ring())
        for budget, size, ends in [((Q(77, 2), 39), 7, 2), ((39, 39), 8, 0)]:
            row = at_budget(model, budget)
            adj = {i: set() for i in row['active_ids']}
            for a, b in row['core_pairs']:
                adj[a].add(b)
                adj[b].add(a)
            seen, todo = set(), [0]
            while todo:
                i = todo.pop()
                seen.add(i)
                todo.extend(adj[i]-seen)
            self.assertEqual(seen, set(adj))
            self.assertEqual(sorted(map(len, adj.values())), [1]*ends + [2]*(size-ends))

    def test_maps_on_rational_grid(self):
        data = ring()
        model = compile_board(data)
        prices = [c['prices'] for c in model['controls']]
        for z in product([Q(i, 6) for i in range(6, 25)], repeat=2):
            carriers = {i for i, box in enumerate(data['boxes']) if contains(box, z)}
            if not carriers:
                with self.assertRaises(ValueError):
                    to_chain(model, z)
                continue
            y = to_chain(model, z)
            u = to_box(model, y)
            self.assertTrue(all(0 <= a <= b for a, b in zip(u, z)))
            self.assertEqual(price(u, data['prices']), price(y, prices))
            for i in carriers:
                self.assertTrue(contains(data['boxes'][i], u))
            for c, weight in zip(model['controls'], y):
                if weight:
                    self.assertLessEqual(carriers, set(c['face']))
        # The full affordable setting can use a handle absent from the core.
        y = to_chain(model, (3, Q(11, 4)))
        self.assertEqual(y, (0, Q(1, 2), 0, 0, 0, 0, Q(1, 2), 0))
        self.assertEqual(to_box(model, y), (3, 2))
        self.assertEqual(price(y, prices), (8, 7))
        self.assertNotIn(6, at_budget(model, (37, 35))['active_ids'])

    def test_boundary_contacts_and_duplicates(self):
        # Four strips share exactly a single point. Two strips coincide.
        data = {'outer': [3, 2, 0], 'prices': [[2], [1], ['1/7']], 'rail_price': ['4/3'],
                'boxes': [[[1, 0, 0], [2, 1, 0]], [[1, 0, 0], [2, 1, 0]],
                          [[2, 1, 0], [3, 2, 0]], [[1, 1, 0], [3, 1, 0]]]}
        model = compile_board(data)
        self.assertEqual(len(model['controls']), 15)
        self.assertEqual(len(model['allowed_pairs']), 50)
        self.assertEqual(to_chain(model, (2, 1, 0)), (0,)*14+(1,))
        self.assertNotIn(14, at_budget(model, ('139/10',))['active_ids'])
        self.assertIn(14, at_budget(model, (14,))['active_ids'])
        for indices in [(0, 4, 10, 14), (1, 4, 14), (14,)]:
            y = [Q(int(i in indices), len(indices)) for i in range(15)]
            z = to_box(model, y)
            self.assertEqual(price(z, model['source']['prices']),
                             price(y, [c['prices'] for c in model['controls']]))
            self.assertTrue(contains(data['boxes'][0], z))

    def test_motion_direction(self):
        model = compile_board(ring())
        src = model['source']['prices']
        dst = [c['prices'] for c in model['controls']]
        for a, b in model['allowed_pairs']:
            ys = [tuple(int(k == i) for k in range(8)) for i in (a, b, a)]
            zs = [to_box(model, y) for y in ys]
            self.assertTrue(all(p < q for p, q in zip(travel(zs, src), travel(ys, dst))))
        # The reverse map controls setting price. Applying it pointwise to
        # this short motion would overspend both variation allowances.
        zs = [(3, 2), (3, Q(5, 2))]
        ys = [to_chain(model, z) for z in zs]
        self.assertEqual(travel(zs, src), (Q(1, 2), 1))
        self.assertEqual(travel(ys, dst), (14, 10))
        self.assertEqual(to_box(model, ys[0]), to_box(model, ys[1]))

    def test_fractional_irregular_grid(self):
        model = compile_board({'outer': [5], 'rail_price': ['7/3'], 'prices': [['3/5']],
                               'boxes': [[['1/3'], [4]], [['4/3'], [5]]]})
        self.assertEqual(to_chain(model, ['13/12']), (Q(1, 2), 0, Q(1, 2)))
        self.assertEqual(to_box(model, ['1/2', 0, '1/2']), (Q(5, 6),))
        self.assertEqual(at_budget(model, ['43/5'])['active_ids'], [0, 1, 2])
        self.assertEqual(at_budget(model, ['859/100'])['active_ids'], [0])
        source = json.loads(json.dumps(model, default=encode))['source']
        self.assertEqual(compile_board(source), model)

    def test_malformed(self):
        for key, value in [('rail_price', [1]), ('rail_price', [0, 1]), ('prices', [[1, 2]]),
                           ('prices', [[0, 2], [1, 1]]), ('outer', [4, 4.5]), ('boxes', []),
                           ('boxes', [[[1, 0], [0, 2]]]), ('boxes', [[[0, 0], [1, 2]]]),
                           ('boxes', [[[1, 1], [2, 5]]])]:
            with self.assertRaises(ValueError):
                compile_board(dict(ring(), **{key: value}))
        model = compile_board(ring())
        for y in [[Q(1, 2), Q(1, 2)]+[0]*6, [0]*8, [1], [-1, 2]+[0]*6]:
            with self.assertRaises(ValueError):
                to_box(model, y)
        with self.assertRaises(ValueError):
            at_budget(model, [1])


if __name__ == '__main__':
    unittest.main()
