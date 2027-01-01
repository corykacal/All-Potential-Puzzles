"""Exact PL profile checks for section_links.md, independent of manifold recognition."""
from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase, main


def subsets(face):
    for k in range(1, len(face)+1):
        yield from map(frozenset, combinations(face, k))


def profile(x, faces, boundary):
    return max(min(x[i] for i in face) for face in faces - boundary)


class SectionLinks(TestCase):
    def test_two_triangles(self):
        # A disk with an interior edge, so a vertex-only profile would vanish.
        triangles = [(0, 1, 2), (0, 2, 3)]
        edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
        faces = set().union(*(subsets(t) for t in triangles))
        boundary = set().union(*(subsets(e) for e in edges))
        for row in product(range(9), repeat=4):
            if sum(row) != 8 or (row[1] and row[3]):
                continue
            x = [F(t, 8) for t in row]
            self.assertEqual(profile(x, faces, boundary), min(x[0], x[2]))
        for sig in boundary:
            link = {s-sig for s in faces if sig < s}
            bd = {s-sig for s in boundary if sig < s}
            for tau in link:
                x = {i: F(i+1, 32) for i in tau}
                share = (1-sum(x.values()))/len(sig)
                x.update({i: share for i in sig})
                v = [x.get(i, 0) for i in range(4)]
                self.assertEqual(profile(v, faces, boundary), profile(v, link, bd))

    def test_exact_lifts_can_cross_boundary(self):
        # A triangle. Circle directions use the square of sup radius one.
        faces = set(subsets(range(3)))
        bd = {f for f in faces if len(f) < 3}
        for i in range(33):
            t = F(i, 32)
            a = abs(2*t-1)
            x = (a/2, a/4, 1-3*a/4)
            u = (1, 4*t-1) if t <= F(1, 2) else (3-4*t, 1)
            g = profile(x, faces, bd)
            z = tuple(g*j for j in u)
            self.assertEqual(max(map(abs, z)), min(x))
            self.assertEqual(z == (0, 0), i == 16)

    def test_wrong_boundary_detected(self):
        facets = [(0, 1, 2), (0, 2, 3)]
        all_faces = set().union(*(subsets(f) for f in facets))
        x = (F(1, 2), 0, F(1, 2), 0)
        all_edges = {s for s in all_faces if len(s) < 3}
        self.assertEqual(profile(x, all_faces, all_edges), 0)
        self.assertEqual(profile(x, all_faces, all_edges-{frozenset((0, 2))}), F(1, 2))


if __name__ == "__main__":
    main()
