"""Independent checks for research/universal/hole_free.md.

Everything is read from the three printed drawings. The checker looks up single
characters, floods walls and positions, and compares the result with the graph.

    python -B lab/test_hole_free.py
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import random
import unittest

if __package__:
    from . import hole_free as H
else:
    import hole_free as H

STEPS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))


def legal(cube):
    xy, xz, yz = cube
    box = product(range(len(xy)), range(len(yz)), range(len(yz[0])))
    return {(x, y, z) for x, y, z in box if xy[x][y] == xz[x][z] == yz[y][z] == "o"}


def around(p):
    return [tuple(a+b for a, b in zip(p, s)) for s in STEPS]


def parts(cells, near):
    """Connected parts of a set of cells."""
    left, out = set(cells), []
    while left:
        part, stack = set(), [left.pop()]
        while stack:
            p = stack.pop()
            part.add(p)
            for q in near(p):
                if q in left:
                    left.remove(q)
                    stack.append(q)
        out.append(part)
    return out


def sides(p):
    r, c = p
    return (r+1, c), (r-1, c), (r, c+1), (r, c-1)


def loose_walls(face):
    """Wall cells that cannot reach the rim through shared edges."""
    rows, columns = len(face), len(face[0])
    wall = {(r, c) for r in range(-1, rows+1) for c in range(-1, columns+1)
            if not (0 <= r < rows and 0 <= c < columns) or face[r][c] == "#"}
    return [p for part in parts(wall, sides) if (-1, -1) not in part for p in part]


def holes(face):
    """Parts of the open region minus its Euler characteristic."""
    cells = {(r, c) for r, row in enumerate(face) for c, s in enumerate(row) if s == "o"}
    edges = sum(((r+1, c) in cells)+((r, c+1) in cells) for r, c in cells)
    blocks = sum({(r+1, c), (r, c+1), (r+1, c+1)} <= cells for r, c in cells)
    regions = len(parts(cells, sides))
    return regions, regions-(len(cells)-edges+blocks)


def open_squares(P):
    return sum({(x+a, y+b, z+c), (x+d, y+e, z+f), (x+a+d, y+b+e, z+c+f)} <= P
               for x, y, z in P
               for (a, b, c), (d, e, f) in combinations(STEPS[::2], 2))


def is_tree(part):
    return sum(q in part for p in part for q in around(p)) == 2*(len(part)-1)


class Cube(unittest.TestCase):
    def one_piece(self, cube, regions=1):
        for face in cube:
            self.assertEqual(loose_walls(face), [])
            self.assertEqual(holes(face), (regions, 0))

    def realizes(self, P, stations, edges):
        """The full definition. stations maps names to seeds of position sets."""
        self.assertEqual(open_squares(P), 0)
        name = {}
        for v, station in stations.items():
            self.assertTrue(station and station <= P)
            self.assertEqual(len(parts(station, around)), 1)
            self.assertTrue(is_tree(station))
            for p in station:
                self.assertNotIn(p, name)
                name[p] = v
        for p, q in ((p, q) for p in name for q in around(p) if q in name):
            self.assertEqual(name[p], name[q])
        found = Counter()
        for corridor in parts(P-set(name), around):
            self.assertTrue(is_tree(corridor))
            ends = [name[q] for p in corridor for q in around(p) if q in name]
            self.assertEqual(len(ends), 2)
            found[tuple(sorted(ends))] += 1
        self.assertEqual(found, Counter(tuple(sorted(e)) for e in edges))


def flood(P, seed, avoid):
    return next(part for part in parts(P-avoid, around) if seed in part)


def ends(face):
    """Columns of the open cells in the first and the last line of the xy drawing."""
    return [[y for y, s in enumerate(line) if s == "o"] for line in (face[1], face[-1])]


def bipartite(cube, p, q, marks, level):
    """Stations of the table: rows at the first x, columns at the last x."""
    P = legal(cube)
    first, last = ends(cube[0])
    tests = {(level, first[i], 3*j+1) for i, j in marks}
    stations = {("row", j): flood(P, (0, first[0], 3*j), tests) for j in range(q)}
    stations.update({("column", i): flood(P, (len(cube[0])-1, last[i], 0), tests)
                     for i in range(p)})
    return P, stations, [(("row", j), ("column", i)) for i, j in marks]


class OnePieceFaces(Cube):
    def table(self, p, q, marks):
        cube = H.pocket_cube(p, q, marks)
        self.assertEqual((len(cube[0]), len(cube[2]), len(cube[2][0])),
                         (2*p+3, 4*p-1, 3*q-1))
        self.one_piece(cube)
        P, stations, edges = bipartite(cube, p, q, marks, 1)
        self.assertEqual(len(P), 4*p*p*q+5*p*q-2*p-q+3*len(marks))
        self.realizes(P, stations, edges)
        other = H.two_sided_cube(p, q, marks)
        self.assertEqual((len(other[0]), len(other[2]), len(other[2][0])),
                         (2*((p+1)//2)+4, 4*p-1, 3*q-1))
        self.one_piece(other)
        self.realizes(*bipartite(other, p, q, marks, 2))

    def test_every_small_table(self):
        for p, q in product((1, 2, 3), repeat=2):
            if p*q <= 6:
                pairs = list(product(range(p), range(q)))
                for bits in range(1 << len(pairs)):
                    self.table(p, q, [m for k, m in enumerate(pairs) if bits >> k & 1])

    def test_random_tables(self):
        rng = random.Random(1)
        for _ in range(60):
            p, q = rng.randint(1, 6), rng.randint(1, 6)
            density = rng.random()
            self.table(p, q, [m for m in product(range(p), range(q))
                              if rng.random() < density])

    def graph(self, n, edges, builder, level):
        k, marks, crossings = H.table(n, edges)
        cube = builder(k, k, marks)
        self.one_piece(cube)
        P = legal(cube)
        self.assertEqual(P, H.positions(cube))
        first, last = ends(cube[0])
        tests = {(level, first[i], 3*j+1) for i, j in crossings}
        stations = {v: flood(P, (len(cube[0])-1, last[v], 0), tests) for v in range(n)}
        for v in range(n):
            self.assertIn((0, first[0], 3*v), stations[v])
        self.realizes(P, stations, edges)
        return len(P)

    def test_named_graphs(self):
        sizes = {"loop": (58, 54), "k5": (655, 510), "k33": (1071, 747),
                 "petersen": (4545, 2845)}
        for name, (n, edges) in H.EXAMPLES.items():
            self.assertEqual((self.graph(n, edges, H.pocket_cube, 1),
                              self.graph(n, edges, H.two_sided_cube, 2)), sizes[name])

    def test_random_multigraphs(self):
        rng = random.Random(2)
        for t in range(80):
            n = rng.randint(1, 7)
            edges = [(rng.randrange(n), rng.randrange(n)) for _ in range(rng.randint(0, 11))]
            builder, level = ((H.pocket_cube, 1), (H.two_sided_cube, 2))[t % 2]
            self.graph(n, edges, builder, level)

    def test_columns_for_a_vertex_cover(self):
        n, edges = H.EXAMPLES["petersen"]
        cover = min((c for c in combinations(range(n), 6)
                     if all(u in c or v in c for u, v in edges)), default=None)
        column = {v: i for i, v in enumerate(cover)}
        marks = {(column[v], v): (v, v) for v in cover}
        tests = {}
        for u, v in edges:
            if u not in column:
                u, v = v, u
            tests[column[u], v] = (u, v)
        cube = H.pocket_cube(6, n, set(marks) | set(tests))
        self.one_piece(cube)
        self.assertEqual((len(cube[0]), len(cube[2]), len(cube[2][0])), (15, 23, 29))
        P = legal(cube)
        cut = {(1, 2*i, 3*j+1) for i, j in tests}
        self.realizes(P, {v: flood(P, (0, 0, 3*v), cut) for v in range(n)}, edges)

    def test_the_checker_notices_damage(self):
        marks = {(0, 0), (1, 1), (0, 1)}
        xy, xz, yz = H.pocket_cube(2, 2, marks)
        self.assertTrue(loose_walls(("ooo", "o#o", "ooo")))
        self.assertEqual(holes(("ooo", "o#o", "ooo")), (1, 1))
        self.assertEqual(loose_walls(("#oo", "o#o", "ooo")), [(1, 1)])
        opened = list(yz)
        self.assertEqual(opened[2][1], "#")
        opened[2] = opened[2][:1]+"o"+opened[2][2:]       # an unmarked pocket
        damaged = (xy, xz, tuple(opened))
        with self.assertRaises(AssertionError):
            self.realizes(*bipartite(damaged, 2, 2, marks, 1))
        self.realizes(*bipartite(damaged, 2, 2, marks | {(1, 0)}, 1))


class TwoPositions(Cube):
    def steps(self, cube, station):
        """Stations joined by bare steps. Return the pairs of names that touch."""
        P = legal(cube)
        self.assertEqual(open_squares(P), 0)
        names = {p: station(*p) for p in P}
        for v in set(names.values()):
            part = {p for p in P if names[p] == v}
            self.assertEqual(len(parts(part, around)), 1)
            self.assertTrue(is_tree(part))
        return P, Counter(tuple(sorted((names[p], names[q]))) for p in P for q in around(p)
                          if p < q and q in P and names[p] != names[q])

    def test_complete_bipartite(self):
        for p, q in product(range(1, 6), repeat=2):
            cube = H.two_combs(p, q)
            self.one_piece(cube)
            P, touching = self.steps(cube, lambda x, y, z: (x, y//2 if x else z//2))
            self.assertEqual(len(P), q*(2*p-1)+p*(2*q-1))
            self.assertEqual(touching, Counter(((0, j), (1, i))
                                               for i in range(p) for j in range(q)))
            cube = H.two_combs(p, q, middle=1)
            self.one_piece(cube)
            P = legal(cube)
            stations = {(x, k): {r for r in P if r[0] == x and r[other] == 2*k}
                        for x, other, count in ((0, 2, q), (2, 1, p)) for k in range(count)}
            self.realizes(P, stations, [((0, j), (2, i)) for i in range(p) for j in range(q)])

    def test_complete_graphs(self):
        for n in range(2, 9):
            cube = H.complete(n)
            self.one_piece(cube)
            self.assertEqual((len(cube[0]), len(cube[2]), len(cube[2][0])),
                             (2, 2*n-3, 2*n-3))
            _, touching = self.steps(cube, lambda x, y, z: y//2 if x else z//2+1)
            self.assertEqual(touching, Counter(combinations(range(n), 2)))

    def test_twelve_step_ring(self):
        P = legal(H.two_combs(2, 2))
        p, route = (0, 0, 0), []
        for axis, step in zip("yyxzzxyyxzzx", (1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1)):
            route.append(p)
            p = tuple(a+step*(axis == b) for a, b in zip(p, "xyz"))
            self.assertIn(p, P)
        self.assertEqual((p, set(route), len(P)), ((0, 0, 0), P, 12))
        self.assertTrue(all(sum(q in P for q in around(r)) == 2 for r in P))


class PunchCard(Cube):
    def test_loose_cells_and_graph(self):
        rng = random.Random(3)
        for _ in range(80):
            p, q = rng.randint(1, 5), rng.randint(1, 5)
            marks = {m for m in product(range(p), range(q)) if rng.random() < .5}
            cube = H.punch_card(p, q, marks)
            self.one_piece(cube[:2])
            loose = {(3*i+1, 3*j+1) for i, j in product(range(p-1), range(q-1))
                     if (i, j) not in marks}
            self.assertEqual(set(loose_walls(cube[2])), loose)
            P = legal(cube)
            tests = {t for t in P if t[0] == 1}
            self.assertEqual(tests, {(1, 3*i+1, 3*j+1) for i, j in marks})
            strips = parts(P-tests, around)
            self.assertEqual(len(strips), p+q)
            for strip in strips:            # planar, connected and without a hole
                self.assertEqual(len({r[0] for r in strip}), 1)
                x = next(iter(strip))[0]
                flat = ["".join("o" if (x, y, z) in strip else "#" for z in range(3*q-1))
                        for y in range(3*p-1)]
                self.assertEqual(holes(flat), (1, 0))
            touch = {t: [k for k, s in enumerate(strips) for r in around(t) if r in s]
                     for t in tests}
            row = {j: next(k for k, s in enumerate(strips) if (0, 0, 3*j) in s)
                   for j in range(q)}
            column = {i: next(k for k, s in enumerate(strips) if (2, 3*i, 0) in s)
                      for i in range(p)}
            for i, j in marks:
                self.assertEqual(sorted(touch[1, 3*i+1, 3*j+1]), sorted((row[j], column[i])))


class Shadows(Cube):
    def test_shadows_without_holes(self):
        rng = random.Random(4)
        for _ in range(30):
            p, q = rng.randint(1, 4), rng.randint(1, 4)
            marks = {(rng.randrange(p), j) for j in range(q)}
            marks |= {(i, rng.randrange(q)) for i in range(p)}
            marks |= {m for m in product(range(p), range(q)) if rng.random() < .4}
            plain, cube = H.pocket_cube(p, q, marks), H.pocket_cube(p, q, marks, sheet=True)
            self.one_piece(cube)
            P = legal(cube)
            for (a, b), face in zip(((0, 1), (0, 2), (1, 2)), cube):
                self.assertEqual({(t[a], t[b]) for t in P},
                                 {(r, c) for r, line in enumerate(face)
                                  for c, s in enumerate(line) if s == "o"})
            extra = P-legal(plain)
            X = 2*p+3
            sheet = {t for t in extra if t[0] == X+1}
            self.assertEqual(sheet, set(product([X+1], range(2*p, 4*p-1), range(3*q-2))))
            self.assertEqual(extra-sheet, {(X, 2*p, 0)})


def loop_of(P):
    """Remove dead ends and walk round the single loop that is left."""
    core = set(P)
    while True:
        tips = [p for p in core if sum(q in core for q in around(p)) < 2]
        if not tips:
            break
        core -= set(tips)
    if any(sum(q in core for q in around(p)) != 2 for p in core):
        raise ValueError("more than one loop")
    start = min(core)
    loop, last, here = [start], None, start
    while True:
        following = next(q for q in around(here) if q in core and q != last)
        last, here = here, following
        if here == start:
            break
        loop.append(here)
    if len(loop) != len(core):
        raise ValueError("more than one loop")
    return loop


def knot_determinant(loop):
    """Colouring determinant of a closed lattice walk, from a generic shadow."""
    n = len(loop)
    bends = [loop[i] for i in range(n)
             if any(2*loop[i][k] != loop[i-1][k]+loop[(i+1) % n][k] for k in range(3))]
    a, b = Fraction(1, 101), Fraction(1, 211)
    flat = [(y+a*x, z+b*x) for x, y, z in bends]
    m, under = len(bends), []
    for i, j in combinations(range(m), 2):
        p, q, r, s = flat[i], flat[(i+1) % m], flat[j], flat[(j+1) % m]
        if (i+1) % m == j or (j+1) % m == i:
            continue
        d, e = (q[0]-p[0], q[1]-p[1]), (s[0]-r[0], s[1]-r[1])
        det = d[0]*e[1]-d[1]*e[0]
        if det == 0:
            if (r[0]-p[0])*d[1] == (r[1]-p[1])*d[0]:
                span = sorted((w[0]-p[0])*d[0]+(w[1]-p[1])*d[1] for w in (r, s))
                if span[1] >= 0 and span[0] <= d[0]**2+d[1]**2:
                    raise ValueError("overlapping shadow")
            continue
        t = ((r[0]-p[0])*e[1]-(r[1]-p[1])*e[0])/det
        u = ((r[0]-p[0])*d[1]-(r[1]-p[1])*d[0])/det
        if t in (0, 1) and 0 <= u <= 1 or u in (0, 1) and 0 <= t <= 1:
            raise ValueError("vertex in the shadow of an edge")
        if 0 < t < 1 and 0 < u < 1:
            high = [bends[k][0]+w*(bends[(k+1) % m][0]-bends[k][0]) for k, w in ((i, t), (j, u))]
            over, below = ((i, t), (j, u)) if high[0] > high[1] else ((j, u), (i, t))
            under.append((below, over))
    under.sort()
    spots = [low for low, _ in under]
    size = len(under)
    rows = []
    for k, (_, over) in enumerate(under):
        arc = sum(s < over for s in spots) % size
        row = [0]*size
        row[arc] += 2
        row[k] -= 1
        row[(k+1) % size] -= 1
        rows.append([Fraction(v) for v in row])
    matrix, value = [r[:-1] for r in rows[:-1]], Fraction(1)
    for c in range(size-1):
        pivot = next((r for r in range(c, size-1) if matrix[r][c]), None)
        if pivot is None:
            return 0
        matrix[c], matrix[pivot] = matrix[pivot], matrix[c]
        value *= matrix[c][c]
        for r in range(c+1, size-1):
            f = matrix[r][c]/matrix[c][c]
            if f:
                matrix[r] = [v-f*w for v, w in zip(matrix[r], matrix[c])]
    return abs(value)


class Knots(Cube):
    def test_strands_keep_their_order(self):
        for p in range(1, 7):
            xy, xz, _ = H.pocket_cube(p, 3, ())
            for line in xy[1:]:
                runs = [r for r in line.split("#") if r]
                self.assertEqual(len(runs), p)
            for line in xz[:-1]:
                self.assertEqual(len([r for r in line.split("#") if r]), 3)

    def test_torus_knots(self):
        for n, shift, determinant in ((2, 1, 1), (5, 2, 3), (7, 2, 5), (9, 2, 7), (7, 3, 3)):
            marks = [(i, i) for i in range(n)]+[(i, (i+shift) % n) for i in range(n)]
            cube = H.pocket_cube(n, n, marks)
            self.one_piece(cube)
            loop = loop_of(legal(cube))
            self.assertEqual(sum(p in {(1, 2*i, 3*j+1) for i, j in marks} for p in loop), 2*n)
            self.assertEqual(knot_determinant(loop), determinant)


if __name__ == "__main__":
    unittest.main()
