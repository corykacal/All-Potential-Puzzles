"""Finite checks for research/spaces/letter_sections.md.  Run time a few seconds.

A tree with edge lengths carries letters.  Each letter lives on a subtree and
is filled at one end vertex.  A cell of the solution space is a word whose
syllables are z^k or z^k X.  Its price is the length of the shortest walk that
meets the letters in order and the filling vertex for every X.  The boundary
replaces X by z - 1 and then cancels in the free product.

The checker keeps nonnegative exponents with bounded total weight, where X has
weight one.  This is a finite subcomplex.  For every component it compares the
Betti numbers of the complex with the sum over full words of the reduced Betti
numbers of the small complexes K in the note.
"""
import random
from itertools import combinations, product

P = 1000003


def rank(rows):
    pivots, r = {}, 0
    for row in rows:
        row = {c: v % P for c, v in row.items() if v % P}
        while row:
            c = max(row)
            if c not in pivots:
                inv = pow(row[c], -1, P)
                pivots[c] = {k: v * inv % P for k, v in row.items()}
                r += 1
                break
            f = row[c]
            for k, v in pivots[c].items():
                w = (row.get(k, 0) - f * v) % P
                if w:
                    row[k] = w
                else:
                    row.pop(k, None)
    return r


class Machine:
    """places[y]: vertices where letter y is present; ends[y]: filling vertex."""

    def __init__(self, n, edges, places, ends, a, b):
        inf = 10 ** 9
        self.n, self.a, self.b = n, a, b
        self.d = [[0 if i == j else inf for j in range(n)] for i in range(n)]
        for u, v, l in edges:
            self.d[u][v] = self.d[v][u] = l
        for k, i, j in product(range(n), repeat=3):
            self.d[i][j] = min(self.d[i][j], self.d[i][k] + self.d[k][j])
        self.places, self.ends, self.memo = places, ends, {}

    def price(self, kind, marked):
        key = kind, marked
        if key not in self.memo:
            cost = {self.a: 0}
            for i, y in enumerate(kind):
                where = [self.ends[y]] if i in marked else self.places[y]
                cost = {v: min(c + self.d[u][v] for u, c in cost.items())
                        for v in where}
            self.memo[key] = min(c + self.d[u][self.b] for u, c in cost.items())
        return self.memo[key]

    def kinds(self, cap, longest):
        out, layer = [], [()]
        while layer:
            out += layer
            layer = [k + (y,) for k in layer if len(k) < longest
                     for y in range(len(self.ends)) if not k or k[-1] != y]
            layer = [k for k in layer if self.price(k, frozenset()) <= cap]
        return out


def normal(word):
    """Word of (letter, exponent, has X).  None means zero."""
    out = []
    for y, k, x in word:
        if out and out[-1][0] == y:
            _, l, w = out.pop()
            if x and w:
                return None
            k, x = k + l, x or w
        if k or x:
            out.append((y, k, x))
    return tuple(out)


def boundary(cell):
    total, sign = {}, 1
    for i, (y, k, x) in enumerate(cell):
        if x:
            for e, s in ((k + 1, sign), (k, -sign)):
                f = normal(cell[:i] + ((y, e, False),) + cell[i + 1:])
                if f is not None:
                    total[f] = total.get(f, 0) + s
            sign = -sign
    return {f: v for f, v in total.items() if v}


def shape(cell):
    return tuple(s[0] for s in cell), frozenset(
        i for i, s in enumerate(cell) if s[2])


def reduced_betti(faces, size):
    """Reduced Betti numbers, entry i for degree i - 1, of a set of faces."""
    faces = [sorted(f for f in faces if len(f) == q) for q in range(size + 2)]
    ranks = [0]
    for q in range(1, size + 2):
        index = {f: i for i, f in enumerate(faces[q - 1])}
        ranks.append(rank([{index[f[:i] + f[i + 1:]]: (-1) ** i
                            for i in range(q)} for f in faces[q]]))
    return [len(faces[q]) - ranks[q] - ranks[q + 1] for q in range(size + 1)]


def check(machine, cap, weight):
    cells = []
    for kind in machine.kinds(cap, weight):
        n = len(kind)
        for marks in product((False, True), repeat=n):
            marked = frozenset(i for i in range(n) if marks[i])
            if machine.price(kind, marked) > cap:
                continue
            for ks in product(range(weight + 1), repeat=n):
                if sum(ks) + len(marked) <= weight and all(
                        k or m for k, m in zip(ks, marks)):
                    cells.append(tuple(zip(kind, ks, marks)))
    known = set(cells)
    parent = {c: c for c in cells}

    def find(c):
        while parent[c] != c:
            parent[c] = parent[parent[c]]
            c = parent[c]
        return c
    faces = {}
    for c in cells:
        faces[c] = boundary(c)
        assert set(faces[c]) <= known          # closed, and prices never rise
        twice = {}
        for f, v in faces[c].items():
            for g, w in boundary(f).items():
                twice[g] = twice.get(g, 0) + v * w
        assert not any(twice.values())
    for c in cells:                            # a cube contains its corners
        low = [normal(tuple((y, k + (e if x else 0), False)
                            for (y, k, x), e in zip(c, es)))
               for es in product((0, 1), repeat=len(c))]
        for g in low:
            parent[find(c)] = find(g)
    groups = {}
    for c in cells:
        groups.setdefault(find(c), []).append(c)
    top = weight + 1
    nontrivial = 0
    for group in groups.values():
        by = [[c for c in group if len(shape(c)[1]) == q] for q in range(top + 1)]
        ranks = [0]
        for q in range(1, top + 1):
            index = {c: i for i, c in enumerate(by[q - 1])}
            ranks.append(rank([{index[f]: v for f, v in faces[c].items()}
                               for c in by[q]]))
        found = [len(by[q]) - ranks[q] - ranks[q + 1] for q in range(top)]
        expected = [0] * top
        for c in by[0]:
            kind = shape(c)[0]
            n = len(kind)
            small = [s for q in range(n + 1) for s in combinations(range(n), q)
                     if machine.price(kind, frozenset(s)) <= cap]
            for i, r in enumerate(reduced_betti(small, n)):
                expected[i] += r
        assert found == expected, (found, expected)
        assert found[0] == 1
        nontrivial += any(found[1:])
    return len(groups), nontrivial


def random_machine(rng):
    n = rng.randint(3, 6)
    edges = [(rng.randrange(v), v, rng.randint(1, 3)) for v in range(1, n)]
    near = [[] for _ in range(n)]
    for u, v, _ in edges:
        near[u].append(v)
        near[v].append(u)
    places, ends = [], []
    for _ in range(rng.randint(1, 3)):
        have = {rng.randrange(n)}
        for _ in range(rng.randint(0, 2)):
            have.add(rng.choice([w for v in have for w in near[v]]))
        rim = [w for v in have for w in near[v] if w not in have]
        if not rim:
            continue
        end = rng.choice(rim)
        places.append(sorted(have | {end}))
        ends.append(end)
    return Machine(n, edges, places, ends, rng.randrange(n), rng.randrange(n))


if __name__ == '__main__':
    # Two capped rings: shafts of length three, cap one unit above the ring.
    rings = Machine(5, [(0, 1, 3), (1, 2, 1), (0, 3, 3), (3, 4, 1)],
                    [[1, 2], [3, 4]], [2, 4], 0, 0)
    seen = {cap: check(rings, cap, 4) for cap in (5, 6, 8, 12, 14, 16)}
    assert seen[5] == (1, 0) and seen[8] == (1, 0) and seen[16] == (1, 0)
    assert seen[6][0] > 1 and seen[12][0] > 1 and seen[14] == (1, 1)
    rng, total, spheres = random.Random(7), 0, 0
    for _ in range(400):
        m = random_machine(rng)
        if not m.ends:
            continue
        cap = m.d[m.a][m.b] + rng.randint(0, 9)
        a, b = check(m, cap, 4)
        total += a
        spheres += b
    print(f'{total} components, {spheres} with positive homology: ok')
