"""Machines with pair rules that realize a given complex.

Two constructions from research/universal/bar_groups.md.

* A complex given by a list of squares: cut it along its walls, let one part
  stand on the regions of each family of disjoint walls, and allow two regions
  together when they share a corner.  `report` compares all poses of this
  machine with the complex.
* The finite cover of a right-angled Artin complex that belongs to a finite
  quotient with the retractions: `Cover`.  Its places are cosets, and no list
  of group elements is needed to test a pair.

    python -B lab/bar_groups.py                 examples
    python -B lab/bar_groups.py --squares FILE  one square per line, four corners in cyclic order
"""
import argparse
import itertools
from collections import defaultdict, deque


class Machine:
    """Parts on finite graphs. tracks[i] maps a place to its neighbours; ok(i, a, j, b) for i < j."""

    def __init__(self, tracks, ok):
        self.tracks, self._ok, self._memo = tracks, ok, {}

    def ok(self, i, a, j, b):
        if i > j:
            i, a, j, b = j, b, i, a
        key = (i, a, j, b)
        if key not in self._memo:
            self._memo[key] = bool(self._ok(i, a, j, b))
        return self._memo[key]

    def legal(self, pose):
        return all(self.ok(i, pose[i], j, pose[j]) for i in range(len(pose)) for j in range(i + 1, len(pose)))

    def poses(self):
        """All poses, found from the pair rules alone."""
        n = len(self.tracks)

        def extend(prefix):
            i = len(prefix)
            if i == n:
                yield tuple(prefix)
                return
            for a in self.tracks[i]:
                if all(self.ok(j, prefix[j], i, a) for j in range(i)):
                    yield from extend(prefix + [a])
        yield from extend([])

    def steps(self, pose):
        for i, a in enumerate(pose):
            for b in self.tracks[i].get(a, ()):
                if all(self.ok(i, b, j, c) for j, c in enumerate(pose) if j != i):
                    yield i, pose[:i] + (b,) + pose[i + 1:]

    def flood(self, start):
        seen, todo = {start}, deque([start])
        while todo:
            for _, q in self.steps(todo.popleft()):
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
        return seen


class Complex:
    """A square complex without loops or double edges, from squares a-b-c-d and further edges."""

    def __init__(self, squares, edges=()):
        self.squares = [tuple(s) for s in squares]
        self.edges = {frozenset(e) for e in edges}
        for a, b, c, d in self.squares:
            self.edges |= {frozenset(e) for e in ((a, b), (b, c), (c, d), (d, a))}
        self.corners = sorted({v for e in self.edges for v in e}, key=repr)
        parent = {}

        def find(x):
            parent.setdefault(x, x)
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for a, b, c, d in self.squares:          # parallel sides point the same way
            for p, q in (((a, b), (d, c)), ((b, c), (a, d))):
                parent[find(p)] = find(q)
                parent[find(p[::-1])] = find(q[::-1])
        self.side = {}
        for e in self.edges:
            a, b = tuple(e)
            self.side[a, b], self.side[b, a] = find((a, b)), find((b, a))
        names = {}
        self.wall = {}
        for (a, b), s in sorted(self.side.items(), key=repr):
            if (a, b) not in self.wall:
                name = names.setdefault(frozenset((s, self.side[b, a])), len(names))
                self.wall[a, b] = self.wall[b, a] = name
        self.walls = sorted(names.values())
        self.near = defaultdict(list)
        for a, b in self.side:
            self.near[a].append(b)

    def faces(self, cube):
        """Faces with one dimension less, for an edge or a square given as a set of corners."""
        if len(cube) == 2:
            return [frozenset([v]) for v in cube]
        return [frozenset(e) for e in itertools.combinations(cube, 2) if frozenset(e) in self.edges] if len(cube) == 4 else []

    def surface(self):
        """Is every link one cycle? If so, Euler characteristic and orientability."""
        link = defaultdict(lambda: defaultdict(set))
        for q in self.squares:
            for k in range(4):
                link[q[k]][q[k - 1]].add(q[(k + 1) % 4])
                link[q[k]][q[(k + 1) % 4]].add(q[k - 1])
        for v in self.corners:
            if any(len(link[v][b]) != 2 for b in self.near[v]):
                return None
            start = next(iter(link[v]))
            seen, todo = {start}, [start]
            while todo:
                for b in link[v][todo.pop()] - seen:
                    seen.add(b)
                    todo.append(b)
            if len(seen) != len(self.near[v]):
                return None
        by_edge = defaultdict(list)
        for k, q in enumerate(self.squares):
            for a, b in zip(q, q[1:] + q[:1]):
                by_edge[frozenset((a, b))].append((k, (a, b)))
        turn, todo, good = {0: 1}, [0], True
        while todo:
            k = todo.pop()
            q = self.squares[k]
            for a, b in zip(q, q[1:] + q[:1]):
                for j, e in by_edge[frozenset((a, b))]:
                    if j != k:
                        t = turn[k] * (-1 if e == (a, b) else 1)
                        if j not in turn:
                            turn[j] = t
                            todo.append(j)
                        good = good and turn[j] == t
        return len(self.corners) - len(self.edges) + len(self.squares), good, len(turn) == len(self.squares)

    def crossings(self):
        return {frozenset((self.wall[a, b], self.wall[b, c])) for a, b, c, d in self.squares}

    def faults(self):
        """Reasons why the complex is not special. Empty for a special one."""
        bad = set()
        cross = self.crossings()
        corner = {(a, frozenset((b, d))) for s in self.squares for a, b, d in
                  ((s[0], s[1], s[3]), (s[1], s[0], s[2]), (s[2], s[1], s[3]), (s[3], s[2], s[0]))}
        for (a, b), s in self.side.items():
            if s == self.side[b, a]:
                bad.add('a wall has one side')
        for a in self.corners:
            for b, d in itertools.combinations(self.near[a], 2):
                if (a, frozenset((b, d))) in corner:
                    if self.wall[a, b] == self.wall[a, d]:
                        bad.add('a wall crosses itself')
                elif self.side[a, b] == self.side[a, d]:
                    bad.add('a wall touches itself')
                elif frozenset((self.wall[a, b], self.wall[a, d])) in cross and self.wall[a, b] != self.wall[a, d]:
                    bad.add('two walls cross and touch')
        return bad

    def regions(self, family):
        """Corner -> region after cutting along the walls of the family."""
        name = {}
        for s in self.corners:
            if s in name:
                continue
            name[s], todo = s, [s]
            while todo:
                a = todo.pop()
                for b in self.near[a]:
                    if b not in name and self.wall[a, b] not in family:
                        name[b] = name[s]
                        todo.append(b)
        return name

    def families(self):
        """Families of walls that do not cross: the two classes of a two-coloring when there is one,
        otherwise greedy families."""
        cross = self.crossings()
        meets = {w: {u for u in self.walls if frozenset((u, w)) in cross and u != w} for w in self.walls}
        color, two = {}, True
        for w in self.walls:
            if w not in color:
                color[w], todo = 0, [w]
                while todo:
                    u = todo.pop()
                    for v in meets[u]:
                        if v not in color:
                            color[v] = 1 - color[u]
                            todo.append(v)
                        two = two and color[v] != color[u]
        if two:
            return [frozenset(w for w in self.walls if color[w] == c) for c in (0, 1) if c in color.values()]
        out = []
        for w in self.walls:
            for f in out:
                if not meets[w] & f:
                    f.add(w)
                    break
            else:
                out.append({w})
        return [frozenset(f) for f in out]

    def machine(self, families=None):
        """One part for each family. Its places are regions ('R', r) and walls ('W', w), and a step leads from
        a region to a wall beside it or back. Returns the machine and the pose of every corner, edge and square."""
        families = self.families() if families is None else families
        maps = [self.regions(f) for f in families]
        tracks = []
        for f, name in zip(families, maps):
            t = {('R', r): set() for r in name.values()}
            for a, b in self.side:
                w = self.wall[a, b]
                if w in f:
                    t.setdefault(('W', w), set()).add(('R', name[a]))
                    t['R', name[a]].add(('W', w))
            tracks.append(t)
        cubes = [(v,) for v in self.corners] + [tuple(e) for e in self.edges] + self.squares
        pose = {}
        for c in cubes:
            crossed = {self.wall[a, b] for a, b in itertools.combinations(c, 2) if (a, b) in self.wall}
            pose[frozenset(c)] = tuple(
                ('W', next(iter(crossed & f))) if crossed & f else ('R', name[c[0]]) for f, name in zip(families, maps))
        together = {(i, p[i], j, p[j]) for p in pose.values() for i, j in itertools.combinations(range(len(p)), 2)}
        return Machine(tracks, lambda i, a, j, b: (i, a, j, b) in together), pose


def report(cx, families=None):
    """Compare a complex with its machine, using all poses allowed by the pair rules."""
    machine, pose = cx.machine(families)
    every, image = set(machine.poses()), set(pose.values())
    faces = {(pose[c], pose[d]) for c in pose for d in cx.faces(c)}
    faces |= {(b, a) for a, b in faces}
    piece = machine.flood(pose[frozenset(cx.corners[:1])])
    steps = {(p, q) for p in every for _, q in machine.steps(p)}
    inside = {(p, q) for p, q in steps if p in piece}
    sides = all(len(n) == 2 for t in machine.tracks for p, n in t.items() if p[0] == 'W')
    one = len(image) == len(pose) and sides
    return {
        'parts': len(machine.tracks), 'places': [len(t) for t in machine.tracks],
        'corners': len(cx.corners), 'edges': len(cx.edges), 'squares': len(cx.squares),
        'poses': len(every), 'reachable': len(piece),
        'exact': one and every == image and steps == faces,
        'piece': one and piece == image and inside == faces}


class Quotient:
    """The quotient of a right-angled Artin group in which generators have order m and
    commutators of generators are central of order m. It keeps all retractions."""

    def __init__(self, letters, joined, m):
        self.letters, self.m = tuple(letters), m
        self.joined = {frozenset(e) for e in joined}
        self.apart = [(i, j) for i, j in itertools.combinations(range(len(self.letters)), 2)
                      if frozenset((self.letters[i], self.letters[j])) not in self.joined]
        self.one = ((0,) * len(self.letters), (0,) * len(self.apart))

    def mul(self, a, b):
        x, z, y, w, m = a[0], a[1], b[0], b[1], self.m
        return (tuple((p + q) % m for p, q in zip(x, y)),
                tuple((p + q + x[j] * y[i]) % m for p, q, (i, j) in zip(z, w, self.apart)))

    def inv(self, a):
        x, z, m = a[0], a[1], self.m
        return tuple(-p % m for p in x), tuple((x[j] * x[i] - p) % m for p, (i, j) in zip(z, self.apart))

    def gen(self, v, sign=1):
        return tuple(sign % self.m if u == v else 0 for u in self.letters), self.one[1]

    def keep(self, s, a):
        """Retraction onto the subgroup of the letters in s."""
        on = [u in s for u in self.letters]
        return (tuple(p if k else 0 for p, k in zip(a[0], on)),
                tuple(p if on[i] and on[j] else 0 for p, (i, j) in zip(a[1], self.apart)))

    def coset(self, s, a):
        """Name of the coset of a: its element without letters of s."""
        return self.mul(a, self.inv(self.keep(s, a)))

    def meet(self, s, c, t, d):
        """Do the coset of c for s and the coset of d for t meet? Project 1 to one, then to the other."""
        x = self.mul(c, self.keep(s, self.coset(t, d)))
        return self.coset(t, x) == d and self.coset(s, x) == c

    def elements(self):
        for x in itertools.product(range(self.m), repeat=len(self.letters)):
            for z in itertools.product(range(self.m), repeat=len(self.apart)):
                yield x, z


class Cover:
    """The cover of the right-angled Artin complex for a quotient, as a machine with one part per letter.

    Place ('R', c): a region without walls of letter v. Place ('W', c): a wall of letter v.
    `walls` may restrict each track to some walls."""

    def __init__(self, q, walls=None):
        self.q = q
        self.rest = {v: frozenset(u for u in q.letters if u != v) for v in q.letters}
        self.link = {v: frozenset(u for u in q.letters if frozenset((u, v)) in q.joined) for v in q.letters}
        self.walls = walls

    def region(self, v, a):
        return 'R', self.q.coset(self.rest[v], a)

    def wall(self, v, a):
        return 'W', self.q.coset(self.link[v], a)

    def pose(self, a, clique=()):
        return tuple(self.wall(v, a) if v in clique else self.region(v, a) for v in self.q.letters)

    def ok(self, i, a, j, b):
        u, v = self.q.letters[i], self.q.letters[j]
        if a[0] == b[0] == 'W' and frozenset((u, v)) not in self.q.joined:
            return False
        s = self.link[u] if a[0] == 'W' else self.rest[u]
        t = self.link[v] if b[0] == 'W' else self.rest[v]
        return self.q.meet(s, a[1], t, b[1])

    def machine(self):
        q, tracks = self.q, []
        for v in q.letters:
            t = defaultdict(set)
            source = q.elements() if self.walls is None else (w[1] for w in self.walls[v])
            for a in source:
                w, r, s = self.wall(v, a), self.region(v, a), self.region(v, q.mul(a, q.gen(v)))
                for x in (r, s):
                    t[w].add(x)
                    t[x].add(w)
            if self.walls is not None:
                t.setdefault(self.region(v, q.one), set())
            tracks.append(dict(t))
        return Machine(tracks, self.ok)

    def cliques(self):
        for k in range(len(self.q.letters) + 1):
            for s in itertools.combinations(self.q.letters, k):
                if all(frozenset(e) in self.q.joined for e in itertools.combinations(s, 2)):
                    yield s


class Labelled:
    """A finite special complex with letters: step[x][v, sign] is the corner behind the edge."""

    def __init__(self, arrows, joined):
        self.joined = {frozenset(e) for e in joined}
        self.letters = sorted({v for _, v, _ in arrows})
        self.step = defaultdict(dict)
        for x, v, y in arrows:
            assert (v, 1) not in self.step[x] and (v, -1) not in self.step[y]
            self.step[x][v, 1], self.step[y][v, -1] = y, x

    def local_isometry(self):
        """Joined letters at one corner span a square."""
        for x, out in self.step.items():
            for (u, a), (v, b) in itertools.permutations(out, 2):
                if u != v and frozenset((u, v)) in self.joined:
                    y = self.step[out[u, a]].get((v, b))
                    if y is None or y != self.step[out[v, b]].get((u, a)):
                        return False
        return True

    def realize(self, m, limit=200000):
        """The finite cover given by the quotient with modulus m, and the machine whose piece it is.

        Checks the two conditions on the quotient, floods the machine from the pair rules and
        compares the poses with the cubes of the cover."""
        q = Quotient(self.letters, self.joined, m)
        base = min(self.step, key=repr)
        seen, todo = {(base, q.one)}, deque([(base, q.one)])
        while todo:
            x, a = todo.popleft()
            for (v, s), y in self.step[x].items():
                n = (y, q.mul(a, q.gen(v, s)))
                if n not in seen:
                    seen.add(n)
                    todo.append(n)
                    assert len(seen) <= limit
        cover = Cover(q)
        embedded = len({a for _, a in seen}) == len(seen)
        kept = {v: {cover.wall(v, a) for x, a in seen if (v, 1) in self.step[x]} for v in self.letters}
        clean = all((v, 1) in self.step[x] or cover.wall(v, a) not in kept[v] for x, a in seen for v in self.letters) and \
            all((v, -1) in self.step[x] or cover.wall(v, q.mul(a, q.gen(v, -1))) not in kept[v]
                for x, a in seen for v in self.letters)
        cubes = {cover.pose(a, c) for c in cover.cliques() for x, a in seen if all((v, 1) in self.step[x] for v in c)}
        result = {'sheets': len(seen) // len(self.step), 'embedded': embedded, 'clean': clean,
                  'parts': len(self.letters), 'cubes': len(cubes)}
        if embedded and clean:
            machine = Cover(q, kept).machine()
            piece = machine.flood(cover.pose(q.one))
            result['reachable'] = len(piece)
            result['piece'] = piece == cubes
        return result


def bars_to_squares(sizes, studs):
    """Poses of straight bars with forbidden pairs, returned as plain squares and edges without bar names."""
    poses = [p for p in itertools.product(*map(range, sizes))
             if not any(p[i] == a and p[j] == b for i, a, j, b in studs)]
    legal, number = set(poses), {p: k for k, p in enumerate(poses)}

    def up(p, i):
        return p[:i] + (p[i] + 1,) + p[i + 1:]
    edges = [(number[p], number[up(p, i)]) for p in poses for i in range(len(sizes)) if up(p, i) in legal]
    squares = [(number[p], number[up(p, i)], number[up(up(p, i), j)], number[up(p, j)]) for p in poses
               for i, j in itertools.combinations(range(len(sizes)), 2)
               if {up(p, i), up(p, j), up(up(p, i), j)} <= legal]
    return squares, edges


def product_squares(rows):
    """Squares of a surface in the product of two complete graphs on four points.

    Row e, one string for each of the edges 01 02 03 12 13 23 of the first graph, names a closed walk in the second."""
    out = []
    for (a, b), walk in zip(itertools.combinations(range(4), 2), rows):
        for c, d in zip(walk, walk[1:] + walk[:1]):
            out.append(((a, c), (b, c), (b, d), (a, d)))
    return out


# Two parts on a track with four branch points. Row 01 = "0213" says: while the first part is halfway between
# its points 0 and 1, the second part can walk around 0-2-1-3.
GENUS_TWO = ('0213', '013', '012', '013', '012', '')
SIX_CROSSCAPS = ('0132', '0123', '0213', '0123', '0213', '')
FIVE_BARS = ((3,) * 5, ((0, 1, 2, 1), (1, 1, 3, 1), (1, 0, 2, 0), (1, 2, 4, 1), (2, 2, 4, 1)))
# Index two in a product of two free groups: the loops a, c change the sheet, b, d do not.
TWISTED = Labelled([(x, v, x ^ (v in 'ac')) for x in (0, 1) for v in 'abcd'], ('ac', 'ad', 'bc', 'bd'))
# A torus of two by two squares without one square.
HOLED_TORUS = Labelled(
    [((0, j), 'h0', (1, j)) for j in (0, 1)] + [((1, j), 'h1', (0, j)) for j in (0, 1)] +
    [((i, 0), 'v0', (i, 1)) for i in (0, 1)] + [((i, 1), 'v1', (i, 0)) for i in (0, 1)],
    (('h0', 'v1'), ('h1', 'v0'), ('h1', 'v1')))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--squares', help='file with one square per line')
    a = p.parse_args()
    if a.squares:
        with open(a.squares) as f:
            cx = Complex([line.split() for line in f if line.strip()])
        print('faults:', sorted(cx.faults()) or 'none')
        print(report(cx))
        return
    for name, rows in (('Genus two', GENUS_TWO), ('Six crosscaps', SIX_CROSSCAPS)):
        cx = Complex(product_squares(rows))
        chi, oriented, _ = cx.surface()
        print(name, ' Euler characteristic', chi, ' orientable', oriented, ' faults', sorted(cx.faults()) or 'none')
        print('  two families of walls ', report(cx))
        print('  one part for each wall', report(cx, [frozenset([w]) for w in cx.walls]))
    for name, x in (('Torus with a hole', HOLED_TORUS), ('Twisted product', TWISTED)):
        print(name, ' local isometry', x.local_isometry())
        for m in (2, 3):
            print('  modulus', m, x.realize(m))


if __name__ == '__main__':
    main()
