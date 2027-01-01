"""Check emitted geometry and topology without running a CAD application."""
from collections import Counter
from itertools import combinations, product
import json
import re
import unittest

if __package__:
    from .tilt_solid import example, scad
else:
    from tilt_solid import example, scad


DIMS = dict(pitch=10, B=4, a=1.25, r=0.5, wall=1)


def read_board(code):
    def field(name):
        return json.loads(re.search(rf"^{name} = (.*);$", code, re.M)[1])

    rooms = [tuple(p) for p in field("rooms")]
    links = [(tuple(p), tuple(x+d for x, d in zip(p, e))) for p, e in field("links")]
    bounds = []
    for name, sign in (("low", -1), ("high", 1)):
        row = re.search(rf"^{name} = (.*);$", code, re.M)[1]
        pos, mask = map(json.loads, re.findall(r"\[[^]]+\]", row))
        bounds.append(tuple(field("P")*x+sign*(field("B")+field("wall"))*m
                            for x, m in zip(pos, mask)))
    return rooms, links, bounds


class TiltSolid(unittest.TestCase):
    def test_face_planes_and_winding(self):
        code = scad([(0, 0, 0)], **DIMS)
        match = re.search(r"polyhedron\(points=(.*), faces=(.*), convexity=1\);", code)
        points, faces = map(json.loads, match.groups())
        self.assertEqual((len(set(map(tuple, points))), len(faces)), (14, 12))
        # Unscaled coordinates. Derive all 12 supporting halfspaces from
        # |u|+|v| <= 2, independently of the mesh's facet list.
        planes = set()
        for n in product((-1, 0, 1), repeat=3):
            if n.count(0) != 1:
                continue
            vals = [sum(x*y for x, y in zip(n, p)) for p in points]
            self.assertEqual(max(vals), 2)
            planes.add(frozenset(i for i, d in enumerate(vals) if d == 2))
        self.assertEqual(planes, set(map(frozenset, faces)))
        edges = Counter()
        for f in faces:
            for k in range(4):
                edges[f[k], f[k-1]] += 1
                a, b, c = (points[f[i]] for i in (k-2, k-1, k))
                det = sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3))
                self.assertLess(det, 0)  # clockwise from outside
        self.assertEqual(len(edges), 48)
        self.assertTrue(all(edges[v, u] == 1 for u, v in edges))

    def test_induced_links(self):
        cells = [(-3, -1, 0), (0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 0, -1)]
        code = scad(cells, **DIMS)
        self.assertEqual(code, scad(reversed(cells+cells), **DIMS))
        rooms, links, bounds = read_board(code)
        self.assertEqual(rooms, sorted(cells))
        expected = [(p, q) for p, q in combinations(sorted(cells), 2)
                    if sum(abs(x-y) for x, y in zip(p, q)) == 1]
        self.assertCountEqual(links, expected)
        self.assertEqual(bounds, [(-35, -15, -15), (15, 15, 5)])

    def test_sections(self):
        cells = [(-1, 0, -2), (0, 0, -2), (0, 0, -1), (0, 0, 2)]
        rooms, links, bounds = read_board(scad(cells, **DIMS))
        cuts = [bounds[0][2], -20, -10, 20, bounds[1][2]]
        counts, edges = Counter(), Counter()
        for i in range(4):
            partial, lines, (lo, hi) = read_board(scad(cells, **DIMS, slab=i))
            self.assertEqual((lo, hi), (bounds[0][:2]+(cuts[i],), bounds[1][:2]+(cuts[i+1],)))
            counts.update(partial)
            edges.update(lines)
        self.assertEqual(counts, {p: 2 for p in rooms})
        self.assertEqual(edges, {(p, q): 2 if p[2] == q[2] else 1 for p, q in links})

    def test_example(self):
        rooms, links, bounds = read_board(example())
        self.assertEqual((len(rooms), len(links)), (1080, 1092))
        self.assertEqual(bounds, [(-5, -5, -5), (615, 615, 615)])
        self.assertIn((24, 60, 36), rooms)
        self.assertEqual(read_board(example(slab=62))[2][0][2], 610)

    def test_rejections(self):
        for override in (dict(pitch=9), dict(B=3.5), dict(a=0.5), dict(r=0),
                         dict(wall=-1), dict(wall=True), dict(r=float("nan")),
                         dict(pitch=float("inf")), dict(pitch=10**400),
                         dict(slab=2), dict(slab=-1),
                         dict(slab=0.5)):
            with self.assertRaises(ValueError, msg=str(override)):
                scad([(0, 0, 0)], **(DIMS | override))
        for cells in (None, [], [1], [(2, 3)], [(0, 0, 0.1)], [(0, 0, True)]):
            with self.assertRaises(ValueError):
                scad(cells, **DIMS)


if __name__ == "__main__":
    unittest.main()
