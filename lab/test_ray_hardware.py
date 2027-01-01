"""Exact direction checks for ray_hardware.md."""
from itertools import combinations, product
import unittest


def diff(x, y):
    return tuple(a-b for a, b in zip(x, y))


def det(x, y, z):
    a, b, c = x
    d, e, f = y
    g, h, i = z
    return a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g)


def faces(facets):
    all_faces = {frozenset(v) for f in facets for k in range(1, len(f)+1)
                 for v in combinations(f, k)}
    return [sorted((v for v in all_faces if len(v) == k),
                   key=lambda v: sorted(v)) for k in (1, 2, 3)]


class RayTests(unittest.TestCase):
    def test_two_copies(self):
        groups = faces([(0, 1, 2), (3, 4, 5)])
        x = 71
        u, w = {}, {}
        for data, colors in ((u, groups), (w, groups[:2])):
            for axis, color in enumerate(colors):
                for v in color:
                    row = []
                    for j in range(3):
                        x = (x*x+17) % 1000003
                        row.append(1000003 if j == axis else x)
                    data[v] = tuple(row)
        points = list(u.values())+list(w.values())
        self.assertEqual(min(abs(det(*p)) for p in combinations(points, 3)),
                         56670026009568)
        sync = conflicts = 0
        for axis, color in enumerate(groups[:2]):
            for a, b, c in product(color, repeat=3):
                if a != b:
                    self.assertNotEqual(det(diff(u[a], w[b]), diff(u[c], w[c]),
                                            tuple(int(i == axis) for i in range(3))), 0)
                    sync += 1
        for left, right in combinations(groups, 2):
            for a, b in product(left, right):
                if a < b:
                    continue
                rivals = [(i, j) for i, j in product(left, right)
                          if i < j and i != a and j != b]
                for (c, d), (e, f) in product(rivals, repeat=2):
                    old = det(u[c], u[d], u[b])*det(w[e], u[f], w[a])
                    new = det(w[e], u[f], u[b])*det(u[c], u[d], u[a])
                    self.assertNotEqual(old, new)
                    conflicts += 1
        self.assertEqual((sync, conflicts), (360, 1584))


if __name__ == '__main__':
    unittest.main()
