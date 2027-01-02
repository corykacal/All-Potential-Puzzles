"""Rational section and incidence checks for research/departure/surface_twist.md."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from unittest import TestCase, main


def edges(polygon):
    return zip(polygon, polygon[1:] + polygon[:1])


def point(n, j):
    """Parabola, in fifths, centered on the original n vertices."""
    t = F(j, 5)
    return t - F(n-1, 2), t*t - F((n-1)*(2*n-1), 6)


def sides(poly):
    for (x, y), (u, v) in edges(poly):
        yield v-y, x-u, x*v-y*u


def hull_faces(i, tile, xy):
    """Faces cut out by simultaneous saturation of both polygon tests."""
    m = len(tile)//2
    small = [tuple(t/(m*m) for t in point(m, j*5)) for j in range(m)]
    big = [xy[j] for j in tile]
    vertices = {}
    for j, (x, y) in enumerate(small):
        vertices['a', i, j] = x, y, 0, 0, 0
    for j, (u, v) in enumerate(big):
        x, y = small[j % m]
        vertices['b', tile[j]] = 0, 0, u, v, 1
        vertices['c', i, j] = 3*x/4, 3*y/4, u/2, v/2, F(1, 2)
    # These coordinates are before the invertible X translation and shear.
    faces = set()
    for (a, b, k), (f, g, h), lower in product(sides(small), sides(big), (True, False)):
        face = set()
        for label, (x, y, u, v, d) in vertices.items():
            first = k*(2-d if lower else 3-3*d) - 2*(a*x+b*y)
            second = h*d - f*u - g*v
            assert first >= 0 and second >= 0
            if first == second == 0:
                face.add(label)
        if face:
            faces.add(frozenset(face))
    return {t for t in faces if not any(t < s for s in faces)}


def connected(graph):
    seen = set()
    todo = [next(iter(graph))]
    while todo:
        v = todo.pop()
        seen.add(v)
        todo.extend(graph[v] - seen)
    return seen == set(graph)


class SurfaceTwist(TestCase):
    def test_four_coordinate_collar(self):
        for u, scale, time in product((F(0), F(1, 3), F(1)), (0, 1, 3), (F(0), F(2, 7), F(1))):
            # All entries have exact rational length, including reflected directions.
            for v in [(0, 0, 0, 2), (1, 1, 1, 1), (1, 1, 1, -1)]:
                rho = 2*scale
                x, y = u-(1-u)*rho, [u*scale*z for z in v]
                norm = u*rho
                self.assertEqual(sum(t*t for t in y), norm*norm)
                self.assertEqual(norm+u-x, rho)
                # The inverse is the larger root of the collar quadratic.
                self.assertEqual(u*u+(norm-x)*u, norm)
                self.assertGreaterEqual(2*u, x-norm)
                self.assertEqual((1-time)*x+time*u, u-(1-u)*(1-time)*rho)
                self.assertEqual([(1-time)*z for z in y], [u*(1-time)*scale*z for z in v])

    def check_surface(self, c):
        n = max(6, 2*((c+1)//2))
        center = list(range(0, 5*n, 5))
        ears = [list(range(5*i, 5*i+6)) for i in range(c-1)]
        boundary = sorted(set(center).union(*ears))
        xy = {j: point(n, j) for j in boundary}
        tiles = [center] + ears
        graph = Counter(frozenset(pair) for tile in tiles for pair in edges(tile))
        chords = [e for e in graph if graph[e] == 2]
        self.assertEqual(len(chords), c-1)
        self.assertEqual({e for e in graph if graph[e] == 1},
                         {frozenset(e) for e in edges(boundary)})
        for tile in tiles + [boundary]:
            for a, b, k in sides([xy[j] for j in tile]):
                values = [k-a*xy[j][0]-b*xy[j][1] for j in tile]
                self.assertGreaterEqual(min(values), 0)
                self.assertEqual(values.count(0), 2)

        # Points along a hole ray normalize into the central polygon.
        lines = list(sides([xy[j] for j in center])) + list(sides([xy[j] for j in boundary]))
        rho = min(k/(2*(abs(a)+abs(b))) for a, b, k in lines)
        self.assertGreater(rho, 0)
        M = max(abs(x) for row in xy.values() for x in row)
        T = 101*c + 4*(M+12*c+2)/rho
        self.assertLess((M+12*c+2)/(T+1), rho/2)
        for i in range(1, c):
            self.assertLess((12*i+2)/(T+1), (12*i+10)/(T+5))
        for edge in chords:
            p, q = (xy[j] for j in edge)
            x, y = (p[0]+q[0])/2, (p[1]+q[1])/2
            values = [k-a*x-b*y for a, b, k in lines]
            self.assertEqual(values.count(0), 1)
            self.assertGreaterEqual(min(values), 0)
            self.assertLess(rho/(8*M)*max(abs(x), abs(y)), rho/2)

        simplices = set()
        moves = []

        def add(cell):
            for k in range(1, len(cell)+1):
                simplices.update(map(frozenset, combinations(cell, k)))

        for i, tile in enumerate(tiles):
            exposed = hull_faces(i, tile, xy)
            for j in range(len(tile)):
                pair = j, (j+1) % len(tile)
                low = [('a', i, z % (len(tile)//2)) for z in pair]
                mid = [('c', i, z) for z in pair]
                high = [('b', tile[z]) for z in pair]
                for a, b, u, v in (low+mid, mid+high):
                    cell = a, b, u, v
                    exposed.remove(frozenset(cell))
                    add(cell)
                    moves.extend([(cell, (a, b, v)), ((a, u, v), (a, v))])
            self.assertFalse(exposed)

        for j, k in edges(boundary):
            add([('o',), ('b', j), ('b', k)])
        for i, chord in enumerate(chords):
            rim = [('o',)] + [('b', j) for j in sorted(chord)]
            hole = [('h', i, j) for j in range(3)]
            for (a, b), (u, v) in zip(edges(rim), edges(hole)):
                add((a, b, v))
                add((a, u, v))
                moves.extend([((a, u, v), (u, v)), ((a, b, v), (a, v))])
            moves.extend(((a, u), (u,)) for a, u in zip(rim, hole))
        for cell, face in moves:
            cell, face = frozenset(cell), frozenset(face)
            self.assertIn(face, simplices)
            self.assertEqual({s for s in simplices if face < s}, {cell})
            simplices.difference_update((cell, face))

        counts = Counter(map(len, simplices))
        self.assertEqual(max(counts), 3)
        self.assertEqual(counts[1]-counts[2]+counts[3], 2-c)
        links = defaultdict(lambda: defaultdict(set))
        oriented = defaultdict(list)
        for tri in simplices:
            if len(tri) != 3:
                continue
            abc = sorted(tri)
            for i, v in enumerate(abc):
                a, b = abc[i-2], abc[i-1]
                links[v][a].add(b)
                links[v][b].add(a)
                oriented[frozenset((a, b))].append((tri, 1 if a < b else -1))
        self.assertEqual(len(links), counts[1])
        for link in links.values():
            self.assertEqual(set(map(len, link.values())), {2})
            self.assertTrue(connected(link))
        dual = defaultdict(dict)
        for (a, u), (b, v) in oriented.values():
            dual[a][b] = dual[b][a] = -u*v
        self.assertEqual(len(dual), counts[3])
        signs = {next(iter(dual)): 1}
        todo = list(signs)
        consistent = True
        while todo:
            a = todo.pop()
            for b, rel in dual[a].items():
                if b not in signs:
                    signs[b] = rel*signs[a]
                    todo.append(b)
                consistent &= signs[b] == rel*signs[a]
        self.assertEqual(len(signs), counts[3])
        self.assertFalse(consistent)

    def test_crosscaps(self):
        for c in range(1, 13):
            with self.subTest(c=c):
                self.check_surface(c)


if __name__ == '__main__':
    main()
