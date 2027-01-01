"""Verify the nine-stage witness geometrically and by two algebraic checks."""
from collections import Counter
import unittest

if __package__:
    from . import order_five as model
    from .test_third_row import diagonal
    from .turn_orders import presentation
else:
    import order_five as model
    from test_third_row import diagonal
    from turn_orders import presentation


def arcs(face):
    return tuple(zip(face, face[1:]+face[:1]))


def boundary(faces):
    directed = Counter(edge for t in faces for edge in arcs(t))
    return directed - Counter({(v, u): n for (u, v), n in directed.items()})


def edges(faces):
    return Counter(tuple(sorted(e)) for t in faces for e in arcs(t))


class Five(unittest.TestCase):
    def connected(self, pairs, vertices):
        reached = {min(vertices)}
        while reached != vertices:
            more = {v for p in pairs if reached.intersection(p) for v in p}
            self.assertTrue(more - reached)
            reached.update(more)

    def test_disks(self):
        polygon = tuple(range(9))
        rim = edges([polygon])
        for labels, faces in model.DISKS:
            vertices = set(range(len(labels)))
            graph = edges(faces)
            self.connected(graph, vertices)
            self.assertEqual(set(labels[9:]).intersection(labels[:9]), set())
            self.assertEqual(len(vertices)-len(graph)+len(faces), 1)
            self.assertEqual(boundary(faces), Counter(arcs(polygon)))
            self.assertEqual({e for e in graph if graph[e] == 1}, set(rim))
            self.assertTrue(set(graph.values()) <= {1, 2})
            for v in vertices:
                link = [tuple(w for w in t if w != v) for t in faces if v in t]
                degree = Counter(x for pair in link for x in pair)
                self.connected(link, set(degree))
                expected = {u: 2-rim[tuple(sorted((u, v)))] for u in degree}
                self.assertEqual(degree, expected)

    def test_gluing(self):
        a, b = model.triangles()
        self.assertEqual(boundary(a), Counter(arcs(model.P) + arcs(model.Q)*2))
        self.assertEqual(boundary(b), Counter(arcs(model.P)*2 + arcs((0, 4, 3))))
        shared = set(edges([model.P, model.Q]))
        self.assertEqual(set(edges(a)) & set(edges(b)), shared)
        counts = edges(a+b)
        self.assertEqual(len(counts), 30)
        self.assertEqual(set(x for t in a+b for x in t), set(range(9)))
        self.assertEqual(counts, {e: 3 if e in shared else 2 for e in counts})
        self.assertEqual(len({tuple(sorted(t)) for t in a+b}), 22)
        self.assertTrue(all(len(set(t)) == 3 for t in a+b))
        interiors = [x for labels, _ in model.DISKS for x in labels[9:]]
        self.assertEqual(sorted(interiors), [5, 6, 7, 8])

    def test_orders(self):
        faces = sorted(tuple(sorted(t)) for disk in model.triangles() for t in disk)
        self.assertEqual(diagonal(faces), (30, [1]*21+[5]))
        for loop in (model.P, model.Q):
            order, value = presentation(faces, loop+(0,))
            self.assertEqual(order, 5)
            self.assertNotEqual(value, 0)

    def test_local_charge_bound(self):
        for d in range(2, 8):
            for x in range(-d, d+1):
                for y in range(-d, d+1):
                    if abs(x)+abs(y) > d or (x+2*y) % 5:
                        continue
                    self.assertEqual((2*x-y) % 5, 0)
                    self.assertLessEqual(abs(x+2*y)+abs(2*x-y), 5*(d-2))


if __name__ == "__main__":
    unittest.main()
