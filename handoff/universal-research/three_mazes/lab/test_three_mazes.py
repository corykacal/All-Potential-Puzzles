"""Audit three_mazes.py from the three faces alone. Nothing below reuses its enumeration of poses.

audit() scans the whole box, reads the station of a pose from ruler marks, cuts the rest into corridors, checks the
exactness conditions of research/three_mazes.md and rebuilds the graph with its parallel edges and loops.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import random
import unittest

if __package__:
    from . import three_mazes as tm
else:
    import three_mazes as tm

planar = tm.planar
K33 = 6, [(a, b) for a in (0, 2, 4) for b in (1, 3, 5)]
PETERSEN = 10, [(i, (i+1) % 5) for i in range(5)]+[(i, i+5) for i in range(5)]+[(5+i, 5+(i+2) % 5) for i in range(5)]
HEAWOOD = 14, [(i, (i+1) % 14) for i in range(14)]+[(i, (i+5) % 14) for i in range(0, 14, 2)]


def complete(n):
    return n, list(combinations(range(n), 2))


def neighbours(p):
    x, y, z = p
    return (x+1, y, z), (x-1, y, z), (x, y+1, z), (x, y-1, z), (x, y, z+1), (x, y, z-1)


def scan(m):
    xs = range(min(a for a, _ in m.xy), max(a for a, _ in m.xy)+1)
    ys = range(min(b for _, b in m.xy), max(b for _, b in m.xy)+1)
    zs = range(min(b for _, b in m.xz), max(b for _, b in m.xz)+1)
    return {(x, y, z) for x in xs for y in ys if (x, y) in m.xy for z in zs if (x, z) in m.xz and (y, z) in m.yz}


def parts(cells):
    left, out = set(cells), []
    while left:
        todo = [left.pop()]
        piece = set(todo)
        while todo:
            for q in neighbours(todo.pop()):
                if q in left:
                    left.discard(q)
                    piece.add(q)
                    todo.append(q)
        out.append(piece)
    return out


def squares(cells):
    for x, y, z in cells:
        near = [q for q in ((x+1, y, z), (x, y+1, z), (x, y, z+1)) if q in cells]
        for a, b in combinations(near, 2):
            far = a[0]+b[0]-x, a[1]+b[1]-y, a[2]+b[2]-z
            if far in cells:
                yield (x, y, z), a, b, far


def collapses(cells):
    """Remove corners one at a time while the link of the corner is connected with Euler characteristic one. Such a link
    is a contractible part of the surface of an octahedron, so removal keeps the homotopy type of the complex of all
    full cubes. True means that one corner is left, hence that the complex is contractible."""
    left, todo = set(cells), sorted(cells)
    while todo:
        p = todo.pop()
        if p not in left or len(left) == 1:
            continue
        near = [q for q in neighbours(p) if q in left]
        arms = [tuple(u-v for u, v in zip(q, p)) for q in near]

        def whole(chosen):
            return all(tuple(c+sum(t) for c, t in zip(p, zip(*part))) in left
                       for k in range(2, len(chosen)+1) for part in combinations(chosen, k))

        def square_to(a, b):
            return not any(u*v for u, v in zip(a, b))
        sides = [(a, b) for a, b in combinations(arms, 2) if square_to(a, b) and whole((a, b))]
        faces = [t for t in combinations(arms, 3) if all(square_to(a, b) for a, b in combinations(t, 2)) and whole(t)]
        seen = set(arms[:1])
        for _ in arms:
            seen |= {c for a, b in sides if a in seen or b in seen for c in (a, b)}
        if arms and len(seen) == len(arms) and len(arms)-len(sides)+len(faces) == 1:
            left.discard(p)
            todo += near
            todo += [tuple(c+u+v for c, u, v in zip(p, a, b)) for a, b in sides]
    return len(left) == 1


def read_gate(m, poses):
    """A station is what its marked interval of x positions shows in one piece with the gate."""
    out = {}
    for v, (lo, hi) in m.info['ruler'].items():
        slab = [p for p in poses if 2*lo <= p[0] <= 2*hi]
        out[v], = [s for s in parts(slab) if any(abs(y) < 2 and abs(z) < 2 for _, y, z in s)]
    return out


def read_board(m, poses):
    """A low pin is read on the avenue ruler, a high pin on the street ruler. A middle pin is at home where both agree."""
    avenue = [v if kind == 'v' else None for kind, v in m.info['columns']]
    street = [v if kind == 'v' else None for kind, v in m.info['rows']]
    out = {}
    for p in poses:
        a, b = avenue[p[0]//3], street[p[1]//3]
        v = (a, a if a == b else None, b)[p[2]]
        if v is not None:
            out.setdefault(v, set()).add(p)
    return out


def audit(case, m, n, edges, flat=True):
    poses = scan(m)
    stations = (read_gate if m.info['kind'] == 'gate' else read_board)(m, poses)
    case.assertEqual(set(stations), set(range(n)))
    case.assertEqual({v: frozenset(s) for v, s in stations.items()}, m.stations)
    name = {}
    for v, s in stations.items():
        case.assertEqual(len(parts(s)), 1)
        for p in s:
            case.assertNotIn(p, name)
            name[p] = 'v', v
    corridors = parts(poses-set(name))
    for i, c in enumerate(corridors):
        name.update(dict.fromkeys(c, ('e', i)))
    doors = [[] for _ in corridors]
    for p in poses:
        for q in neighbours(p):
            if q in poses and name[p] != name[q] and name[p][0] == 'e':
                case.assertEqual(name[q][0], 'v')
                doors[name[p][1]].append(name[q][1])
            elif q in poses and name[p] != name[q]:
                case.assertEqual(name[q][0], 'e')           # no step joins two stations
    count = 0
    for four in squares(poses):
        count += 1
        case.assertEqual(len({name[q] for q in four}), 1)   # no square contains a door
    if flat:
        case.assertEqual(count, 0)
    for piece in list(stations.values())+corridors:
        case.assertTrue(collapses(piece))
    case.assertTrue(all(len(d) == 2 for d in doors))
    case.assertEqual(Counter(tuple(sorted(d)) for d in doors), Counter(tuple(sorted(e)) for e in edges))
    return poses


def graphs(n):
    """One labelled graph of each isomorphism type."""
    pairs, seen = list(combinations(range(n), 2)), set()
    moves = [[pairs.index(tuple(sorted((g[a], g[b])))) for a, b in pairs] for g in permutations(range(n))]
    for bits in range(1 << len(pairs)):
        if bits not in seen:
            seen.update(sum(1 << g[i] for i in range(len(pairs)) if bits >> i & 1) for g in moves)
            yield [pairs[i] for i in range(len(pairs)) if bits >> i & 1]


class Gate(unittest.TestCase):
    def check_gate(self, m):
        """The third face never depends on the graph."""
        for p in product(range(-9, 10), repeat=2):
            y, z = p
            fixed = (y == 0) != (z == 0) or p in {(1, 1), (1, -1), (-1, 1)}
            inside = min(a for a, _ in m.yz) <= y <= max(a for a, _ in m.yz) and min(b for _, b in m.yz) <= z <= max(b for _, b in m.yz)
            self.assertEqual(p in m.yz, fixed and inside)
        self.assertEqual(sum(abs(y) < 2 and abs(z) < 2 for y, z in m.yz), 7)

    def test_all_small_graphs(self):
        for n in range(1, 6):
            for edges in graphs(n):
                m = tm.route(n, edges)
                audit(self, m, n, edges)
                self.check_gate(m)
                self.bound(m, n, edges)
                m = tm.direct(n, edges, tries=40)
                audit(self, m, n, edges)
                self.check_gate(m)
                self.assertEqual(tm.travel(m)[0], 2*n-2)

    def bound(self, m, n, edges):
        k = len(edges)
        alone = n-len({v for e in edges for v in e})
        if k:
            log = next(t for t in range(99) if 2**t >= 2*k)
            self.assertEqual(tm.travel(m)[0], 4*k*(log+1)+2*alone-2)
            self.assertLessEqual(max(tm.travel(m)[1:]), 6*k+2)

    def test_named(self):
        for n, edges in (K33, PETERSEN, complete(7)):
            audit(self, tm.direct(n, edges, tries=400), n, edges)
            m = tm.route(n, edges)
            audit(self, m, n, edges)
            self.bound(m, n, edges)
        self.assertFalse(planar(K33[1]) or planar(PETERSEN[1]) or planar(complete(5)[1]))

    def test_loops_and_parallels(self):
        rng = random.Random(3)
        for case in [(1, [(0, 0)]), (1, [(0, 0)]*3), (2, [(0, 1)]*4), (3, [(2, 2), (0, 1), (1, 0), (1, 1)])]+[
                (n, [(rng.randrange(n), rng.randrange(n)) for _ in range(rng.randrange(8))]) for n in (1, 2, 3, 4, 5, 6) for _ in range(3)]:
            m = tm.route(*case)
            audit(self, m, *case)
            self.bound(m, *case)
            audit(self, tm.one_maze(*case), *case, flat=False)

    def test_any_drawing(self):
        """Random drawings in four pages, read one spine point at a time. Each arc is one edge."""
        rng = random.Random(9)
        for _ in range(40):
            k, arcs = rng.randrange(2, 9), []
            for _ in range(rng.randrange(3*k)):
                p, q = sorted(rng.sample(range(k), 2))
                c = rng.choice('NSEW')
                if all(not (p < a < q < b or a < p < b < q) for a, b, d in arcs if c == d):
                    arcs.append((p, q, c))
            m = tm.book(k, arcs)
            audit(self, m, k, [a[:2] for a in arcs])
            self.check_gate(m)

    def test_five_flat_parts(self):
        """Any faces beside the fixed gate. Removing at most four steps for each x leaves a planar graph."""
        rng, rich = random.Random(12), 0
        for _ in range(60):
            xs, side, share = range(7), range(-4, 5), rng.uniform(.6, 1)
            xy, xz = ({(x, t) for x in xs for t in side if rng.random() < share} for _ in range(2))
            poses = {(x, y, z) for x, y in xy for z in side if (x, z) in xz and (y, z) in tm.gate(4, 4, 4, 4)}
            links = [(p, q) for p in poses for q in neighbours(p) if q in poses and p < q]
            far = {p: abs(p[1]) > 1 or abs(p[2]) > 1 for p in poses}
            doors = [(p, q) for p, q in links if far[p] != far[q]]
            self.assertLessEqual(len(doors), 4*len(xs))
            self.assertTrue(planar([e for e in links if far[e[0]] == far[e[1]]]))
            rich += not planar(links)
        self.assertGreater(rich, 10)

    def test_same_page_parallels(self):
        m = tm.book(3, [(0, 2, 'N'), (0, 2, 'N'), (0, 1, 'N'), (0, 1, 'S'), (1, 2, 'E')])
        audit(self, m, 3, [(0, 2), (0, 2), (0, 1), (0, 1), (1, 2)])
        with self.assertRaises(ValueError):
            tm.book(4, [(0, 2, 'N'), (1, 3, 'N')])


class OneMaze(unittest.TestCase):
    def check_combs(self, m):
        for x, z in product(range(tm.travel(m)[0]+1), range(3)):
            self.assertEqual((x, z) in m.xz, (x % 3 != 2, x % 3 == 1, True)[z])
        for y, z in product(range(tm.travel(m)[1]+1), range(3)):
            self.assertEqual((y, z) in m.yz, (True, y % 3 == 1, y % 3 != 2)[z])

    def test_all_small_graphs(self):
        for n in range(1, 6):
            pairs = list(combinations(range(n), 2))
            for bits in range(1 << len(pairs)):
                edges = [e for i, e in enumerate(pairs) if bits >> i & 1]
                m = tm.one_maze(n, edges)
                audit(self, m, n, edges, flat=False)
                self.check_combs(m)
                self.assertEqual(tm.travel(m), (max(1, 3*n-5), max(1, 3*n-5), 2))

    def test_named(self):
        for n, edges in (K33, PETERSEN, HEAWOOD, complete(5), complete(9)):
            m = tm.one_maze(n, edges)
            audit(self, m, n, edges, flat=False)
            self.assertEqual(tm.travel(m), (3*n-5, 3*n-5, 2))

    def test_one_plug_per_pair(self):
        """Different labelled graphs differ in one notch per pair of vertices, on the same board."""
        base = tm.one_maze(5, []).xy
        notches = {e: tm.one_maze(5, [e]).xy ^ base for e in combinations(range(5), 2)}
        self.assertTrue(all(len(c) == 1 for c in notches.values()))
        self.assertEqual(len(set.union(*map(set, notches.values()))), 10)
        edges = [(0, 1), (1, 3), (2, 4), (3, 4)]
        self.assertEqual(tm.one_maze(5, edges).xy, base.union(*(notches[e] for e in edges)))


class TwoBars(unittest.TestCase):
    def test_every_small_planar_graph(self):
        """Two bars: all 52 graphs on at most five vertices except the complete one."""
        bad = []
        for n in range(1, 6):
            for edges in graphs(n):
                m = self.flat(n, edges)
                self.assertEqual(m is not None, planar(edges))
                if m is None:
                    bad.append((n, len(edges)))
                else:
                    audit(self, m, n, edges)
        self.assertEqual(bad, [(5, 10)])

    def flat(self, n, edges):
        for order in permutations(range(n)):
            at = {v: i for i, v in enumerate(order)}
            arcs = [tuple(sorted((at[a], at[b]))) for a, b in edges]
            for pages in product('NS', repeat=max(0, len(arcs)-1)):
                try:
                    m = tm.book(n, [(p, q, c) for (p, q), c in zip(arcs, ('N',)+pages)], {v: (i, i) for v, i in at.items()})
                except ValueError:
                    continue
                # freeze the third bar on the full line z = 0 and reopen the spine points
                xy = {p for p in m.xy if p[1] or p[0] % 2 == 0}
                top = max(b for _, b in xy), min(b for _, b in xy)
                xz, yz = {(x, 0) for x, _ in xy}, {(y, 0) for y in range(top[1], top[0]+1)}
                poses = tm.space(xy, xz, yz)
                stations = {v: frozenset(tm.flood((2*i, 0, 0), {p for p in poses if p[0] == 2*i})) for v, i in at.items()}
                return tm.Machine(xy, xz, yz, stations, m.info)
        return None

    def test_windows_are_planar(self):
        """Any set of positions in a window is a part of the full grid, so one test covers all of them."""
        for a, b in ((4, 4), (3, 7), (4, 5)):
            grid = [((x, y), q) for x in range(a) for y in range(b) for q in ((x+1, y), (x, y+1)) if q[0] < a and q[1] < b]
            self.assertTrue(planar(grid))
        self.assertFalse(planar([((x, y, z), q) for x, y, z in product(range(2), range(3), range(3))
                                 for q in ((x+1, y, z), (x, y+1, z), (x, y, z+1)) if q[0] < 2 and q[1] < 3 and q[2] < 3]))

    def test_two_heights_stay_planar(self):
        """Crossing grids hold K55 as single steps. Every way tried here of cutting them into stations and corridors is
        planar with two heights. The same routine meets nonplanar graphs as soon as a third height is added."""
        rng, side, bad, rich = random.Random(8), range(9), {1: 0, 2: 0}, {1: 0, 2: 0}
        for top, rounds in ((1, 200), (2, 40)):
            for _ in range(rounds):
                xy = {(x, y) for x in side for y in side if x % 2 == 0 or y % 2 == 0}
                xy -= set(rng.sample(sorted(xy), rng.randrange(3)))
                poses = {(x, y, z) for x, y in xy for z in range(top+1) if (x % 2 == 0 or z == top) and (y % 2 == 0 or z == 0)}
                cut = {p for p in sorted(poses) if rng.random() < (
                    .9 if 0 < p[2] < top else .05 if top == 2 else .2 if p[0] % 2 == p[1] % 2 else .5)}
                links = self.links(poses, cut)
                rich[top] += len(set(links)) > 8
                bad[top] += not planar(links)
        self.assertEqual(bad[1], 0)
        self.assertGreater(bad[2], 20)
        self.assertGreater(rich[1], 30)

    def test_single_steps_are_not_corridors(self):
        """With two heights nine single steps can already join three avenues to three streets, which is not planar."""
        poses = {(x, y, z) for x, y in product(range(5), repeat=2) for z in range(2) if (x, y)[z] % 2 == 0}
        self.assertEqual(len(poses), 30)
        self.assertFalse(planar([(p, q) for p in poses for q in neighbours(p) if q in poses]))

    def links(self, poses, cut):
        """Shrink the set of corridor poses until each corridor touches at most two stations. Return pairs of stations."""
        while True:
            name = {p: i for i, s in enumerate(parts(poses-cut)) for p in s}
            out, wrong = [], set()
            for c in parts(cut):
                ends = {name[q] for p in c for q in neighbours(p) if q in name}
                if len(ends) == 2:
                    out.append(tuple(sorted(ends)))
                elif ends and len(ends) != 1:
                    wrong |= c
            if not wrong:
                return out
            cut = cut-wrong


class Clearance(unittest.TestCase):
    """Peg of half-width r in slots of half-width r+e. All numbers are exact."""

    def boxes(self, a, b, face, e):
        """Drawn points, edges and filled squares of a face near (a,b), each widened by e."""
        for p in product(range(int(a)-2, int(a)+4), range(int(b)-2, int(b)+4)):
            for d in product((0, 1), repeat=2):
                if all((p[0]+i, p[1]+j) in face for i in range(d[0]+1) for j in range(d[1]+1)):
                    yield p[0]-e, p[0]+d[0]+e, p[1]-e, p[1]+d[1]+e

    def near(self, a, b, face, e):
        return any(l <= a <= r and u <= b <= v for l, r, u, v in self.boxes(a, b, face, e))

    def fits(self, a, b, face, r, e):
        """The closed square peg of half-width r at (a,b) lies in the slot of half-width r+e. Exact cover test."""
        box = list(self.boxes(a, b, face, r+e))
        xs = sorted({a-r, a+r} | {t for t in {u for v in box for u in v[:2]} if a-r < t < a+r})
        ys = sorted({b-r, b+r} | {t for t in {u for v in box for u in v[2:]} if b-r < t < b+r})
        return all(any(l <= (x+y)/2 <= q and u <= (c+d)/2 <= v for l, q, u, v in box) for x, y in zip(xs, xs[1:]) for c, d in zip(ys, ys[1:]))

    def test_rounding_and_slots(self):
        rng, seen = random.Random(11), 0
        for e, r in ((Q(1, 5), Q(1, 4)), (Q(2, 5), Q(1, 2)), (Q(1, 10), Q(4, 5))):
            for _ in range(5):
                size = range(4)
                faces = [{p for p in product(size, repeat=2) if rng.random() < .75} for _ in range(3)]
                xy, xz, yz = faces
                poses = {p for p in product(size, repeat=3) if (p[0], p[1]) in xy and (p[0], p[2]) in xz and (p[1], p[2]) in yz}

                def free(c):
                    return self.near(c[0], c[1], xy, e) and self.near(c[0], c[2], xz, e) and self.near(c[1], c[2], yz, e)

                def snap(t):
                    k = t.numerator//t.denominator
                    return min(max((t-k-e)/(1-2*e), Q(0)), Q(1))+k
                for _ in range(120):
                    c = tuple(Q(rng.randrange(-4, 35), 10) for _ in range(3))
                    studs = all(max(abs(u-i), abs(v-j)) >= 1-e for face, (u, v) in zip(faces, (c[:2], c[::2], c[1:]))
                                for i, j in product(range(-2, 6), repeat=2) if (i, j) not in face)
                    self.assertEqual(free(c), studs)
                    self.assertEqual(self.fits(c[0], c[1], xy, r, e), self.near(c[0], c[1], xy, e))
                    if free(c):
                        seen += 1
                        s = tuple(map(snap, c))
                        corners = product(*[{t.numerator//t.denominator, -(-t.numerator//t.denominator)} for t in s])
                        self.assertTrue(all(q in poses for q in corners))
                        self.assertLessEqual(max(abs(u-v) for u, v in zip(c, s)), e)
                        self.assertTrue(all(free(tuple(u+(v-u)*Q(k, 4) for u, v in zip(c, s))) for k in range(5)))
        self.assertGreater(seen, 200)

    def test_moving_all_bars_at_once(self):
        """Steps of 1/5 in any combination of bars connect exactly the legal poses that single steps connect."""
        m = tm.direct(*K33, tries=200)
        m = m._replace(xy={p for p in m.xy if p != (3, 0)})     # one blocked pair cuts some corridors
        poses, e = scan(m), 2
        groups = parts(poses)

        def lanes(face):
            out = set()
            for a, b in face:
                for c, d in ((a, b), (a+1, b), (a, b+1)):
                    if (c, d) in face:
                        out |= {(u, v) for u in range(5*a-e, 5*c+e+1) for v in range(5*b-e, 5*d+e+1)}
            return out
        xy, xz, yz = map(lanes, (m.xy, m.xz, m.yz))
        fine = {(x, y, z) for x, y in xy for z in range(-20, 35) if (x, z) in xz and (y, z) in yz}
        moves, seen = [d for d in product((-1, 0, 1), repeat=3) if any(d)], 0
        for g in groups:
            start = tuple(5*t for t in min(g))
            reach, todo = {start}, [start]
            while todo:
                x, y, z = todo.pop()
                for a, b, c in moves:
                    q = x+a, y+b, z+c
                    if q in fine and q not in reach:
                        reach.add(q)
                        todo.append(q)
            self.assertEqual({tuple(t//5 for t in q) for q in reach if not any(t % 5 for t in q)}, g)
            seen += len(reach)
        self.assertEqual(seen, len(fine))


class Examples(unittest.TestCase):
    def replay(self, poses, pose, goal, text):
        for word in text.split():
            i, d = 'xyz'.index(word[0]), int(word[1:])
            for _ in range(abs(d)):
                pose = pose[:i]+(pose[i]+(d > 0)-(d < 0),)+pose[i+1:]
                self.assertIn(pose, poses)
        self.assertEqual(pose, goal)

    def test_houses(self):
        m = tm.houses()
        poses = audit(self, m, *K33)
        self.assertEqual((tm.travel(m), len(poses)), ((10, 7, 6), 93))
        start, goal, text = (8, 0, -3), (10, -3, 0), 'z+2 y+1 z+1 y+1 x+2 y-1 z+1 y-2 z-1 y-2'
        self.replay(poses, start, goal, text)
        path, ways = tm.solve(m, start, goal)
        self.assertEqual((ways, ' '.join(f'{a}{d:+d}' for a, d in path)), (1, text))

    def test_nine_lifts(self):
        """Every lift can be ridden in eleven rides and no fewer. A ride goes all the way from one floor to the other."""
        m = tm.lifts(3, 3)
        poses = scan(m)
        self.assertEqual((tm.travel(m), len(poses), sum(1 for _ in squares(poses))), ((4, 4, 2), 39, 0))
        name = {p: v for v, s in m.stations.items() for p in s}
        cut = [p for p in poses if p not in name]
        self.assertTrue(all(len(parts(s)) == 1 for s in m.stations.values()))
        ends = [tuple(sorted(name[q] for q in neighbours(p) if q in poses)) for p in cut]
        self.assertEqual(sorted(ends), [(a, b) for a in range(3) for b in range(3, 6)])
        self.assertFalse(any(q in poses and name[p] != name[q] for p in name for q in neighbours(p) if q in name))
        # a state is a floor lane and the set of lifts already ridden
        far = {(v, 0): 0 for v in range(6)}
        todo = list(far)
        for v, seen in todo:
            for i, (a, b) in enumerate(sorted(ends)):
                if v in (a, b):
                    q = a+b-v, seen | 1 << i
                    if q not in far:
                        far[q] = far[v, seen]+1
                        todo.append(q)
        self.assertEqual(min(d for (_, seen), d in far.items() if seen == 511), 11)

    def test_long_cube(self):
        m = tm.long_cube()
        poses, start, goal = scan(m), (5, -3, 0), (10, 0, 4)
        path, ways = tm.solve(m, start, goal)
        self.assertEqual((len(path), ways, tm.travel(m), len(poses)), (51, 1, (10, 8, 8), 113))
        self.replay(poses, start, goal, ' '.join(f'{a}{d:+d}' for a, d in path))
        home, = [s for s in parts(poses) if start in s]
        links = [(p, q) for p in home for q in neighbours(p) if q in home and p < q]
        self.assertEqual((len(home), len(links)-len(home)+1, sum(1 for _ in squares(poses))), (110, 4, 0))
        self.assertFalse(planar(links))


class Solver(unittest.TestCase):
    def test_slides_against_steps(self):
        m = tm.one_maze(*K33)
        path, ways = tm.solve(m, (0, 0, 0), m.stations[2])
        pose = [0, 0, 0]
        for axis, d in path:
            i = 'xyz'.index(axis)
            for _ in range(abs(d)):
                pose[i] += 1 if d > 0 else -1
                self.assertIn(tuple(pose), scan(m))
        self.assertIn(tuple(pose), m.stations[2])
        self.assertGreater(ways, 0)
        self.assertEqual(tm.render(m).count('\n'), 14+3+3+9-1)


if __name__ == '__main__':
    unittest.main()
