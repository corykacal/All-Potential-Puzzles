"""Enumerate extra pieces of the four-mover construction in exact arithmetic."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
import unittest

if __package__:
    from .test_ray_hardware import faces, det
else:
    from test_ray_hardware import faces, det


def marks(groups):
    points = {}
    for i, group in enumerate(groups):
        for j, v in enumerate(group, 1):
            z = (i+F(j, len(group)+1))/3
            p = ((1-z)**2, 2*z*(1-z), z**2)
            points[v] = tuple(c/p[i] for c in p)
            assert max(points[v]) == 1
    assert all(det(*xs) for xs in combinations(points.values(), 3))
    return points


def scaled(x, t):
    return tuple(t*u for u in x)


def sub(x, y):
    return tuple(u-v for u, v in zip(x, y))


def limits(groups, u):
    caps = {}
    for left, right in combinations(groups, 2):
        edges = [(a, b) for a, b in product(left, right) if a < b]
        for v, w in product(left, right):
            if v < w:
                continue
            seen = caps[v, w] = {}
            for a, b in edges:
                if a == v or b == w:
                    continue
                ratio = det(u[a], u[b], u[w])/det(u[a], u[b], u[v])
                if ratio <= 0:
                    continue
                s = ratio/(1+ratio)
                point = sub(scaled(u[v], s), scaled(u[w], 1-s))
                den = det(u[a], u[b], u[v])
                x = det(point, u[b], u[v])/den
                y = -det(u[a], point, u[v])/den
                if x <= 0 or y <= 0:
                    continue
                assert point == sub(scaled(u[a], x), scaled(u[b], y))
                bound = min(F(1), 1/(x+y))
                seen[ratio] = max(seen.get(ratio, 0), bound)
    return caps


def extras(facets):
    groups = faces(facets)
    caps = limits(groups, marks(groups))
    spurs, isolated = [], []
    for (v, w), hits in caps.items():
        others = groups[5-len(v)-len(w)]
        base = [z for z in others if (z < v or v < z) and (z < w or w < z)]
        assert len(base) <= 1
        for ratio, size in hits.items():
            if base:
                spurs.append((v, w, ratio, size, base[0]))
            elif size == 1:
                isolated.append((v, w, ratio))
    for triangle in product(*groups):
        bad = [e for e in combinations(triangle, 2) if e in caps]
        if len(bad) < 2:
            continue
        pair, other = bad[:2]
        joint, = set(pair) & set(other)
        for a, b in product(caps[pair], caps[other]):
            t = {joint: F(1)}
            for (i, j), ratio in ((pair, a), (other, b)):
                if i == joint:
                    t[j] = 1/ratio
                else:
                    t[i] = ratio
            total = sum(t.values())
            if all(t[i]+t[j] <= total*caps[i, j].get(t[i]/t[j], 0) for i, j in bad):
                isolated.append((triangle, tuple(t[v]/total for v in triangle)))
    return len(spurs), len(isolated)


def five_body_histogram(facets):
    """Count unprotected full-scale vertex-triangle coincidences per order."""
    vertices, _, triangles = faces(facets)
    counts = {}
    for p in permutations(vertices):
        for q in permutations(triangles):
            groups = [p, [], q]
            hits = limits(groups, marks(groups))
            isolated = sum(cap == 1 for h in hits.values() for cap in h.values())
            counts[isolated] = 1 + counts.get(isolated, 0)
    return counts


class FourBodies(unittest.TestCase):
    def test_one_extra_selector(self):
        self.assertEqual(five_body_histogram([[0, 1, 2], [0, 2, 3]]),
                         {0: 16, 1: 16, 2: 16})
        self.assertEqual(five_body_histogram([[0, 1, 2], [3, 4, 5]]), {3: 1440})
        self.assertEqual(five_body_histogram(combinations(range(4), 3)),
                         {4: 216, 5: 144, 6: 72, 7: 96, 8: 48})

    def test_single_face(self):
        self.assertEqual(extras([[0, 1, 2]]), (4, 0))

    def test_two_faces(self):
        self.assertEqual(extras([[0, 1, 2], [0, 2, 3]]), (22, 57))
        self.assertEqual(extras([[0, 1, 2], [3, 4, 5]]), (8, 182))

    def test_lower_dimension(self):
        self.assertEqual(extras([[0]]), (0, 0))
        self.assertEqual(extras([[0, 1], [1, 2], [2, 0]]), (0, 2))

    def test_sphere(self):
        self.assertEqual(extras(combinations(range(4), 3)), (84, 444))


if __name__ == "__main__":
    unittest.main()
