"""Exact checks of the projective-plane hull and collapse in surface_body.md."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase, main


SQUARE = ((10, 10), (-10, 10), (-10, -10), (10, -10))
OCTAGON = ((2, 1), (1, 2), (-1, 2), (-2, 1),
           (-2, -1), (-1, -2), (1, -2), (2, -1))


def vertices():
    yield "O", (0, 0, 0, 0, 0)
    for i, a in enumerate(SQUARE):
        yield f"A{i}", (*a, 0, 0, 0)
    for j, (x, y) in enumerate(OCTAGON):
        u, v = SQUARE[j % 4]
        yield f"C{j}", (F(3*u, 4), F(3*v, 4), F(x, 4), F(y, 4), F(1, 2))
        yield f"B{j}", (0, 0, F(x, 2), F(y, 2), 1)


def cells():
    """Read off the exposed hull faces from the two polygon tests."""
    pts = dict(vertices())
    square = ((1, 0), (-1, 0), (0, 1), (0, -1))
    octagon = [(*n, 1) for n in square]
    octagon.extend((a, b, F(3, 2)) for a, b in product((1, -1), repeat=2))
    for (a, b), (c, d, e), (u, v) in product(square, octagon, ((10, 5), (15, 15))):
        face = set()
        for label, (x, y, p, q, t) in pts.items():
            first, second = u-v*t-a*x-b*y, e*t-c*p-d*q
            assert first >= 0 and second >= 0
            if not first and not second:
                face.add(label)
        yield frozenset(face)
    for j in range(8):
        yield frozenset(("O", f"B{j}", f"B{(j+1)%8}"))


class SurfaceBody(TestCase):
    def test_exact_cells_and_collapse(self):
        faces = {frozenset(z) for cell in cells()
                 for k in range(1, len(cell)+1) for z in combinations(cell, k)}
        self.assertEqual(sum(len(f) == 4 for f in faces), 16)

        def collapse(simplex, free):
            s, f = frozenset(simplex), frozenset(free)
            self.assertIn(f, faces)
            self.assertEqual({t for t in faces if f < t}, {s})
            faces.difference_update((s, f))

        for j in range(8):
            bottom = [f"A{(j+k)%4}" for k in (0, 1)]
            middle = [f"C{(j+k)%8}" for k in (0, 1)]
            top = [f"B{(j+k)%8}" for k in (0, 1)]
            for a, b, c, d in (bottom + middle, middle + top):
                collapse((a, b, c, d), (a, b, d))
                collapse((a, c, d), (a, d))
        self.assertEqual(Counter(map(len, faces)), {1: 21, 2: 60, 3: 40})
        for vertex in (f for f in faces if len(f) == 1):
            link = defaultdict(set)
            for tri in faces:
                if len(tri) == 3 and vertex < tri:
                    a, b = tri - vertex
                    link[a].add(b)
                    link[b].add(a)
            self.assertTrue(link)
            self.assertEqual(set(map(len, link.values())), {2})
            seen = set()
            todo = [next(iter(link))]
            while todo:
                a = todo.pop()
                seen.add(a)
                todo.extend(link[a] - seen)
            self.assertEqual(seen, set(link))

    def test_translation_part_of_supports(self):
        for label, (x, y, p, q, _) in vertices():
            if not label.startswith("A"):
                self.assertLess(max(abs(p-x), abs(q-y)), 10)


if __name__ == "__main__":
    main()
