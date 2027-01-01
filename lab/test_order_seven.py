"""Independent geometry, group, additive and size checks for order seven."""
from collections import Counter
from itertools import combinations
import unittest

if __package__:
    from . import order_seven as model
    from .test_order_five import arcs, boundary, edges
    from .test_third_row import diagonal
    from .turn_orders import presentation
else:
    import order_seven as model
    from test_order_five import arcs, boundary, edges
    from test_third_row import diagonal
    from turn_orders import presentation


class Seven(unittest.TestCase):
    def connected(self, pairs, vertices):
        reached = {min(vertices)}
        while reached != vertices:
            more = {v for p in pairs if reached.intersection(p) for v in p}
            self.assertTrue(more - reached)
            reached.update(more)

    def test_local_disks(self):
        for rim, inside, faces in model.DISKS:
            polygon = tuple(range(len(rim)))
            vertices = set(range(len(rim) + len(inside)))
            graph = edges(faces)
            self.connected(graph, vertices)
            self.assertEqual(len(vertices) - len(graph) + len(faces), 1)
            self.assertEqual(boundary(faces), Counter(arcs(polygon)))
            self.assertEqual({e for e in graph if graph[e] == 1}, set(edges([polygon])))
            self.assertEqual(set(graph.values()), {1, 2})
            for v in vertices:
                link = [tuple(w for w in t if w != v) for t in faces if v in t]
                degree = Counter(x for pair in link for x in pair)
                self.connected(link, set(degree))
                self.assertEqual(sorted(degree.values()),
                                 ([1, 1] + [2]*(len(degree)-2)) if v in polygon
                                 else [2]*len(degree))

    def test_identifications(self):
        p, q, r = model.P, model.Q, model.R
        rims = (p+r, p+(0, 4, 3)*2, p+(0, 6, 5)+q+(0, 6, 5))
        self.assertEqual(tuple(rim for rim, _, _ in model.DISKS), rims)
        self.assertEqual([v for _, inner, _ in model.DISKS for v in inner], [7, 8])
        high = set(edges([p, q, r]))
        ordinary = []
        for rim, inside, faces in model.DISKS:
            labels = rim+inside
            for (u, v), degree in edges(faces).items():
                if degree == 2:
                    ordinary.append(tuple(sorted((labels[u], labels[v]))))
        self.assertEqual(len(set(ordinary)), 24)
        self.assertEqual(len(ordinary), 24)
        self.assertTrue(high.isdisjoint(ordinary))
        for rim, patch in zip(rims, model.triangles()):
            self.assertEqual(boundary(patch), Counter(arcs(rim)))
        faces = sum(model.triangles(), ())
        self.assertEqual(len(faces), 25)
        self.assertEqual(len({tuple(sorted(t)) for t in faces}), 25)
        self.assertTrue(all(len(set(t)) == 3 for t in faces))
        self.assertEqual(edges(faces), {e: 3 if e in high else 2
                                       for e in high.union(ordinary)})
        self.assertEqual({v for t in faces for v in t}, set(range(9)))

    def test_orders(self):
        faces = sorted(tuple(sorted(t)) for disk in model.triangles() for t in disk)
        self.assertEqual(diagonal(faces), (33, [1]*24+[7]))
        for loop in (model.P, model.Q, model.R):
            order, value = presentation(faces, loop+(0,))
            self.assertEqual(order, 7)
            self.assertNotEqual(value, 0)

    def test_supports_and_conflicts(self):
        faces = sum(model.triangles(), ())
        for n in range(10):
            for subset in combinations(range(9), n):
                self.assertEqual(any(set(subset) <= set(t) for t in faces),
                                 all(sum(w[i] for i in subset) <= b
                                     for w, b in model.ROWS))
        self.assertEqual(len(model.ROWS), 6)
        demands = [(0, 1, 2), (2, 4, 5), (3, 4, 6),
                   (0, 5, 6), (1, 3, 8), (0, 4, 8)]
        self.assertTrue(all(set(x) != set(f) for x in demands for f in faces))
        legal_pairs = {tuple(sorted(a+b)) for a, b in combinations(faces, 2)}
        for x, y in combinations(demands, 2):
            self.assertIn(tuple(sorted(x+y)), legal_pairs)

    def test_lower_bounds(self):
        expected = {(7, 8): (32, 320, 320, 0, 0),
                    (7, 9): (32, 480, 480, 0, 0),
                    (7, 10): (32, 672, 648, 24, 0),
                    (8, 9): (368, 4904, 4500, 370, 34)}
        for case, values in expected.items():
            counts = model.census(*case)
            keys = ('flows', 'allocations', 'local', 'shared', 'cone')
            self.assertEqual(tuple(counts[key] for key in keys), values)
            self.assertEqual(counts['allocations'], sum(values[2:]))


if __name__ == "__main__":
    unittest.main()
