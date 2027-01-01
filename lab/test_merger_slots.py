"""Check the actual cost graph, including every intermediate stage."""
from fractions import Fraction as F
from itertools import combinations, product
import unittest

if __package__:
    from .merger_slots import network, flat_network, components_diagram
    from .flat_orders import flats, direct_orders
    from .filtration import below, parse, square
else:
    from merger_slots import network, flat_network, components_diagram
    from flat_orders import flats, direct_orders
    from filtration import below, parse, square


def components(n, edges):
    labels = list(range(n))
    for a, b in edges:
        x, y = sorted((labels[a], labels[b]))
        labels = [x if v == y else v for v in labels]
    return tuple(labels)


class Switches(unittest.TestCase):
    def check_kit(self, kit):
        model = kit.model
        pairs = list(combinations(range(model.n), 2))
        corners = pairs+[(i,) for i in range(model.n)]
        # Sum exact readings in ticks for speed. No decision is tied.
        toll = {a: tuple(sum(int(row[i]*kit.scale) for i in a) for row in model.rows)
                for a in corners}
        self.assertTrue(all((x*kit.scale).denominator == 1 for row in model.rows for x in row))
        for grade, costs in kit.caps.items():
            cut = tuple((v-b)*kit.scale for v, b in zip(costs[1:], model.offsets, strict=True))
            self.assertTrue(all(c.denominator == 1 and c % 2 == 1 for c in cut))
            paid = {a for a, bill in toll.items() if all(2*x <= y for x, y in zip(bill, cut))}
            self.assertTrue(all((i,) in paid for i in range(model.n)))
            links = {a for a in paid if len(a) == 2}
            self.assertEqual(links, kit.target(grade))
            expected = components(kit.n, [(a, b) for a, b, g in kit.links if below(g, grade)])
            actual = components(model.n, links)
            self.assertEqual(expected, actual[:kit.n])
            self.assertEqual(set(expected), set(actual))
            self.assertTrue(all(a < kit.n+len(kit.links) <= b for a, b in links))

    def test_flats(self):
        for e, d, cells in (([3, 6, 12, 9, 5], 3, 380), ([3, 6, 12, 9, 5, 10], 4, 528)):
            kit = flat_network(4, e)
            self.check_kit(kit)
            self.assertEqual(len(kit.model.rows), d+1)
            self.assertEqual(sum(1 for _ in kit.model.cells()), cells)
            required = {frozenset(x) for x in flats(e)}
            active = {frozenset((1 << a)+(1 << b) for a, b, g in kit.links if below(g, grade))
                      for grade in kit.caps}
            self.assertEqual(active, required)
        with self.assertRaises(ValueError):
            flat_network(4, e, direct_orders(e)[:-1])

    def test_every_simple_graph(self):
        edges = list(combinations(range(4), 2))
        for mask in range(64):
            kept = [(a, b, (i, 5-i)) for i, (a, b) in enumerate(edges) if mask >> i & 1]
            self.check_kit(network(4, kept, [(0, 0), (5, 5)]+[z for _, _, z in kept]))

    def test_parallel_and_incomparable(self):
        for r in range(1, 6):
            points = list(product(range(2), repeat=r))
            links = [(1, 0, points[1]), (1, 0, points[-2]), (2, 1, points[-1])]
            self.check_kit(network(4, links, points))
        with self.assertRaises(ValueError):
            network(2, [(0, 0, (1,))], [(1,)])

    def test_births(self):
        late = {'levels': [[[0], []], [[1], [[0]]], [[2], [[0], [1]]], [[3], [[0]]]],
                'arrows': [[[1], [2], [1]], [[2], [3], [0, 0]]]}
        for data in (late, square(), {'levels': [[[0], []]], 'arrows': []}):
            levels, arrows = parse(data, allow_empty=True)
            model, caps, radius, marks = components_diagram(data)
            self.assertLessEqual(len(radius), len(next(iter(caps)))+5)
            for g, cap in caps.items():
                threshold = [F(x-y, 2) for x, y in zip(cap[1:], model.offsets)]
                ids = [i for i in range(model.n) if below([r[i] for r in model.rows], threshold)]
                edges = [(a, b) for a, b in combinations(ids, 2)
                         if below([r[a]+r[b] for r in model.rows], threshold)]
                parts = components(model.n, edges)
                labels = [parts[marks[g, i]] for i in range(len(levels[g]))]
                self.assertEqual(len(set(labels)), len(labels))
                self.assertEqual(set(labels), {parts[i] for i in ids})
                for (h, i), token in marks.items():
                    self.assertEqual(token in ids, below(h, g))
                    if token in ids:
                        self.assertEqual(parts[token], labels[arrows[h, g][i]])

    def test_bills(self):
        kit = network(2, [(0, 1, (1,))], [(0,), (1,)])
        model = kit.model
        for a, b in combinations(range(model.n), 2):
            u = [F(i in (a, b), 2) for i in range(model.n)]
            path = model.canonical(u)
            if a == 2 and b == 4:
                self.assertTrue(model.contains(path))
            bill = model.bill(path)
            for grade, cost in kit.caps.items():
                for sign in (1, -1):
                    shifted = [v+F(sign*999, 1000*kit.scale) for v in cost]
                    self.assertEqual(below(bill, shifted), (a, b) in kit.target(grade))


if __name__ == '__main__':
    unittest.main()
