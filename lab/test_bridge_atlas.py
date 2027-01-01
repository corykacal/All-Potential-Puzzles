"""Finite examples and local coordinate identities for bridge_atlas.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
import unittest


def link(facets, face):
    face = frozenset(face)
    return {f - face for f in facets if face <= f}


def edges(facets):
    return {e for f in facets for e in combinations(sorted(f), 2)}


def connected(vertices, pairs):
    reached = {min(vertices)}
    old = set()
    while old != reached:
        old = reached.copy()
        for a, b in pairs:
            if a in reached or b in reached:
                reached.update((a, b))
    return reached == vertices


def closed_surface_euler(faces):
    vertices = set().union(*faces)
    degree = Counter(e for f in faces for e in combinations(sorted(f), 2))
    assert faces and all(len(f) == 3 for f in faces)
    assert set(degree.values()) == {2}
    assert connected(vertices, degree)
    for x in vertices:
        neighbors = link(faces, [x])
        assert connected(set().union(*neighbors), neighbors)
    return len(vertices) - len(degree) + len(faces)


def projective_join():
    plane = ("123", "124", "135", "146", "156",
             "236", "245", "256", "345", "346")
    circle = ((7+i, 7+(i+1) % 5) for i in range(5))
    return {frozenset((*map(int, triangle), a, b))
            for a, b in circle for triangle in plane}


def torus_three(size):
    """Triangulate each unit cube by its six monotone walks, then identify sides."""
    cells = set()
    for start in product(range(size), repeat=3):
        for order in permutations(range(3)):
            state = list(start)
            cell = {start}
            for axis in order:
                state[axis] = (state[axis]+1) % size
                cell.add(tuple(state))
            cells.add(frozenset(cell))
    return cells


def switch_edge(r, vector):
    other = 1-r*(1-max(map(abs, vector)))
    return other, tuple(r*x/other for x in vector)


class BridgeAtlas(unittest.TestCase):
    def test_singular_cycle(self):
        facets = projective_join()
        self.assertEqual(len(facets), 50)
        self.assertTrue(all(len(f) == 5 for f in facets))
        by_type = {e: closed_surface_euler(link(facets, e)) for e in edges(facets)}
        self.assertEqual(Counter(by_type.values()), {1: 5, 2: 45})
        self.assertEqual({e for e, v in by_type.items() if v == 1},
                         {(7, 8), (8, 9), (9, 10), (10, 11), (7, 11)})
        for x in range(7, 12):
            neighbors = link(facets, [x])
            tips = {j for f in neighbors for j in f if j >= 7}
            self.assertEqual(len(tips), 2)
            self.assertTrue(all(len(f & tips) == 1 for f in neighbors))
            a, b = tips
            self.assertEqual(link(neighbors, [a]), link(neighbors, [b]))
            self.assertEqual(closed_surface_euler(link(neighbors, [a])), 1)

    def test_edge_tests_alone_are_insufficient(self):
        size = 3
        torus = torus_three(size)
        poles = [(-1,)*3, (-2,)*3]
        facets = {f | {p} for p in poles for f in torus}
        self.assertEqual(len(facets), 324)
        for e in edges(facets):
            self.assertEqual(closed_surface_euler(link(facets, e)), 2)
        self.assertEqual(link(facets, [poles[0]]), torus)

        # The signed jumps across the x seam define an integral cocycle.
        def jump(a, b):
            return {(size-1, 0): 1, (0, size-1): -1}.get((a[0], b[0]), 0)

        for cell in torus:
            for a, b, c in combinations(sorted(cell), 3):
                self.assertEqual(jump(a, b) + jump(b, c), jump(a, c))
        cycle = [(i % size, 0, 0) for i in range(size+1)]
        pairs = list(zip(cycle, cycle[1:]))
        self.assertTrue({tuple(sorted(e)) for e in pairs} <= edges(torus))
        self.assertEqual(sum(jump(a, b) for a, b in pairs), 1)

    def test_singular_transitions(self):
        count = 0
        for k in range(1, 12):
            r = F(k, 12)
            for v in product((F(i, 3) for i in range(-2, 3)), repeat=3):
                R, w = switch_edge(r, v)
                self.assertEqual(switch_edge(R, w), (r, v))
                self.assertEqual(switch_edge(r, tuple(-x for x in v)),
                                 (R, tuple(-x for x in w)))
                self.assertEqual(R*max(map(abs, w)), r*max(map(abs, v)))
                count += 1
        self.assertEqual(count, 1375)

    def test_collar_interpolation(self):
        for y in (F(1, 10**7), F(1, 5), F(1)):
            for trial in (F(1, 10**8), F(1, 4), F(4, 5)):
                a = min(y, trial)
                h = (y-a)/(1-a)
                self.assertTrue(0 <= h <= 1 and 0 < a < 1)
                self.assertEqual(a+(1-a)*h, y)

    def test_two_ball_charts(self):
        # Rational axial sweep from north to south, reversing across c=0.
        points = [(F(100-i*i, 100+i*i), F(20*i, 100+i*i))
                  for i in range(31)] + [(F(-1), F(0))]
        for p, depth in points + points[::-1]:
            c = max(F(0), F(1, 2)-p)
            for sign in (-1, 1):
                for mu in (F(-1), F(-1, 3), F(0), F(1)):
                    u, v = mu*c, sign*depth
                    self.assertEqual(p*p+v*v+max(0, abs(u)-c)**2, 1)
                for beta, gamma in ((F(0), F(-1)), (F(1), F(0)),
                                    (F(3, 5), F(4, 5)), (F(4, 5), F(-3, 5))):
                    u, v = sign*(c+beta*depth), gamma*depth
                    self.assertEqual(p*p+v*v+max(0, abs(u)-c)**2, 1)
                    for s in (F(1, 2), F(1), F(2)):
                        a = max(F(0), F(1, 2)-s*p)
                        rad = s*s*(p*p+v*v)+max(0, s*abs(u)-a)**2
                        self.assertEqual((rad > 1, rad == 1), (s > 1, s == 1))

    def test_slit_charts(self):
        # One pair of ends. Check distinct principal overlaps and excluded
        # limits, even very close to a cone vertex.
        for radius in (F(1, 10**9), F(2, 3)):
            for b in (F(1, 9), F(1, 2), F(8, 9)):
                T0, T1 = 1+2*b, 5+4*b
                for ell in (F(-1, 2), F(-1, 10**9), F(0), F(1),
                            1+F(1, 10**9), F(3, 2)):
                    left = ell <= 0
                    A, B, T = (1, 3, T0) if left else (5, 9, T1)
                    tag = -ell if left else ell-1
                    t = T/radius
                    self.assertEqual((radius*t-A)/(B-A), b)
                    self.assertEqual(A <= radius*t <= B and tag == 0,
                                     ell in (0, 1))
                    self.assertEqual(-tag if left else tag+1, ell)
                    self.assertEqual(T < 4, left)


if __name__ == "__main__":
    unittest.main()
