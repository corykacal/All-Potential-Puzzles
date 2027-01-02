"""Do steps of single parts, with their squares filled in, keep the loops of a sliding puzzle?

Parts are finite sets of unit cells. They slide in a room, which is a finite set of cells, and never
turn. Touching is allowed. The space of placements is the continuous one, with all parts sliding at
once. It is compared with what single parts can do.

    full      corners are the whole placements, edges the steps of a group of parts along one axis,
              triangles and squares as in the exact cell structure of the space of placements
    single    steps of one part, and a square for two steps that can be made in either order
    repaired  steps of groups that cannot be split, and one polygon for every square that cannot be
              split; the note proves that it has the same loops as `full`

Run `python -B lab/single_piece_squares.py` for the examples of
research/universal/single_piece_squares.md, and add `--search` for the smallest rooms (two minutes).
"""
from itertools import combinations, product
import sys


# ------------------------------------------------------------------ drawings

def solid(*layers):
    """Cells (column, row) of a drawing with the top row first, or (column, row, layer)."""
    cells = []
    for z, text in enumerate(layers):
        rows = text.split('/')
        for y, row in enumerate(reversed(rows)):
            for x, c in enumerate(row):
                if c == '#':
                    cells.append((x, y) if len(layers) == 1 else (x, y, z))
    return frozenset(cells)


def box(*size):
    return frozenset(product(*map(range, size)))


class Puzzle:
    """A room and its moving parts. A placement is a tuple with one translation for every part."""

    def __init__(self, room, parts):
        self.room, self.parts = frozenset(room), [frozenset(p) for p in parts]
        self.d = len(next(iter(self.room)))
        self.n = len(self.parts)
        index = {c: i for i, c in enumerate(sorted(self.room))}
        self.mask = []
        lo = [min(c[a] for c in self.room) for a in range(self.d)]
        hi = [max(c[a] for c in self.room) for a in range(self.d)]
        for p in self.parts:
            low = [min(c[a] for c in p) for a in range(self.d)]
            top = [max(c[a] for c in p) for a in range(self.d)]
            places = {}
            for v in product(*(range(lo[a] - low[a], hi[a] - top[a] + 1) for a in range(self.d))):
                cells = [tuple(c[a] + v[a] for a in range(self.d)) for c in p]
                if all(c in index for c in cells):
                    places[v] = sum(1 << index[c] for c in cells)
            self.mask.append(places)
        found = [((), 0)]
        for places in self.mask:
            found = [(x + (v,), used | m) for x, used in found for v, m in places.items()
                     if not used & m]
        self.legal = {x for x, _ in found}
        self.groups = [s for k in range(1, self.n + 1) for s in combinations(range(self.n), k)]

    def move(self, x, a, group, by=1):
        x = list(x)
        for i in group:
            v = list(x[i])
            v[a] += by
            x[i] = tuple(v)
        return tuple(x)

    def blocks(self, x, a, i, j):
        """Does part j stop part i from making one step up along axis a?"""
        v, w = x[i], x[j]
        there = {tuple(c[k] + w[k] for k in range(self.d)) for c in self.parts[j]}
        return any(tuple(c[k] + v[k] + (k == a) for k in range(self.d)) in there
                   for c in self.parts[i])

    def arrows(self, x, a, group):
        return {(i, j) for i in group for j in group if i != j and self.blocks(x, a, i, j)}


def rings(group, arrows):
    """Strong components of a small directed graph, parts that are in nobody's way first."""
    reach = {i: {i} for i in group}
    for _ in group:
        for i, j in arrows:
            reach[i] |= reach[j]
    seen, out = set(), []
    for i in sorted(group, key=lambda i: len(reach[i])):
        if i not in seen:
            ring = tuple(sorted(j for j in reach[i] if i in reach[j]))
            seen.update(ring)
            out.append(ring)
    return out


def locked(group, arrows):
    return len(rings(group, arrows)) == 1


# ------------------------------------------------------------------ loops

def rank(columns, p=2):
    pivots, r = {}, 0
    for col in columns:
        col = {k: v % p for k, v in col.items() if v % p}
        while col:
            low = max(col)
            if low not in pivots:
                inverse = pow(col[low], -1, p)
                pivots[low] = {k: v*inverse % p for k, v in col.items()}
                r += 1
                break
            f = col[low]
            for k, v in pivots[low].items():
                w = (col.get(k, 0) - f*v) % p
                if w:
                    col[k] = w
                else:
                    col.pop(k, None)
    return r


def chain(word):
    out = {}
    for edge, sign in word:
        out[edge] = out.get(edge, 0) + sign
    return out


class Loops:
    """Corners, edges and closed words that bound a patch. An edge is (corner, axis, group)."""

    def __init__(self, puzzle, edges, patches):
        self.puzzle, self.edges, self.patches = puzzle, edges, patches
        self.beside = {x: [] for x in puzzle.legal}
        for e in edges:
            x, a, s = e
            y = puzzle.move(x, a, s)
            self.beside[x].append((y, e, 1))
            self.beside[y].append((x, e, -1))
        self.root, self.up = {}, {}
        for x in sorted(puzzle.legal):
            if x in self.root:
                continue
            self.root[x] = x
            queue = [x]
            for y in queue:
                for z, e, sign in self.beside[y]:
                    if z not in self.root:
                        self.root[z] = x
                        self.up[z] = (y, e, sign)
                        queue.append(z)

    def pieces(self):
        return len(set(self.root.values()))

    def loops(self, p=2):
        return (len(self.edges) - len(self.puzzle.legal) + self.pieces()
                - rank((chain(w) for w in self.patches), p))

    def way(self, x):
        word = []
        while x in self.up:
            x, e, sign = self.up[x]
            word.append((e, sign))
        return word[::-1]

    def round_trips(self):
        """One closed word for every edge outside the search tree. They span all closed words."""
        tree = {e for _, e, _ in self.up.values()}
        for e in self.edges:
            if e not in tree:
                x, a, s = e
                y = self.puzzle.move(x, a, s)
                yield self.way(x) + [(e, 1)] + [(f, -t) for f, t in reversed(self.way(y))]


def full(P):
    V, edges, patches = P.legal, [], []
    step = {}
    for x in V:
        for a in range(P.d):
            step[x, a] = [s for s in P.groups if P.move(x, a, s) in V]
            edges += [(x, a, s) for s in step[x, a]]
    for x in V:
        for a in range(P.d):
            for s in step[x, a]:
                y = P.move(x, a, s)
                for t in step[y, a]:
                    if not set(s) & set(t):
                        u = tuple(sorted(s + t))
                        patches.append([((x, a, s), 1), ((y, a, t), 1), ((x, a, u), -1)])
                for b in range(a + 1, P.d):
                    for t in step[x, b]:
                        if t in step[y, b]:
                            z = P.move(x, b, t)
                            patches.append([((x, a, s), 1), ((y, b, t), 1),
                                            ((z, a, s), -1), ((x, b, t), -1)])
    return Loops(P, edges, patches)


def single(P):
    V, patches = P.legal, []
    moves = [(a, (i,)) for a in range(P.d) for i in range(P.n)]
    edges = [(x, a, s) for x in V for a, s in moves if P.move(x, a, s) in V]
    for x in V:
        for (a, s), (b, t) in combinations(moves, 2):
            y, z = P.move(x, a, s), P.move(x, b, t)
            if y in V and z in V and P.move(y, b, t) in V:
                patches.append([((x, a, s), 1), ((y, b, t), 1), ((z, a, s), -1), ((x, b, t), -1)])
    return Loops(P, edges, patches)


def repaired(P):
    V, edges, patches = P.legal, [], []
    moves = {}
    for x in V:
        for a in range(P.d):
            moves[x, a] = [s for s in P.groups if P.move(x, a, s) in V]
            edges += [(x, a, s) for s in moves[x, a] if locked(s, P.arrows(x, a, s))]
    have = set(edges)

    def word(x, a, group):
        out = []
        for ring in rings(group, P.arrows(x, a, group)):
            assert (x, a, ring) in have
            out.append(((x, a, ring), 1))
            x = P.move(x, a, ring)
        return out

    def back(w):
        return [(e, -s) for e, s in reversed(w)]

    for x in V:
        for a in range(P.d):
            mine = [s for s in moves[x, a] if (x, a, s) in have]
            for s, t in combinations(mine, 2):
                if not set(s) & set(t):
                    y, z = P.move(x, a, s), P.move(x, a, t)
                    patches.append([((x, a, s), 1), ((y, a, t), 1), ((z, a, s), -1),
                                    ((x, a, t), -1)])
            for b in range(a + 1, P.d):
                for s, t in product(moves[x, a], moves[x, b]):
                    y, z = P.move(x, a, s), P.move(x, b, t)
                    if (P.move(y, b, t) in V
                            and locked(s, P.arrows(x, a, s) | P.arrows(z, a, s))
                            and locked(t, P.arrows(x, b, t) | P.arrows(y, b, t))):
                        patches.append(word(x, a, s) + word(y, b, t) + back(word(z, a, s))
                                       + back(word(x, b, t)))
    return Loops(P, edges, patches)


def compare(P, p=2):
    """Pieces and loops of the space, of single steps, and what single steps lose and add.

    `extra` counts independent loops of single steps that shrink in the space but not through
    single squares. `missed` counts loops of the space that single steps cannot follow."""
    F, S = full(P), single(P)
    filled = [chain(w) for w in F.patches]
    base = rank(filled, p)
    trips = [chain(w) for w in S.round_trips()]
    seen = rank(filled + trips, p) - base
    a, b = F.loops(p), S.loops(p)
    return dict(places=len(P.legal), pieces=F.pieces(), single_pieces=S.pieces(), loops=a,
                single_loops=b, extra=b - seen, missed=a - seen)


# ------------------------------------------------------------------ all holes, for small rooms

def holes(P, which, p=2):
    """Betti numbers in every dimension, for the space or for the cubes of single steps."""
    V = P.legal
    level = {}
    if which == 'single':
        moves = [(a, i) for a in range(P.d) for i in range(P.n)]

        def corners(x, free):
            out = [x]
            for a, i in free:
                out += [P.move(y, a, (i,)) for y in out]
            return out
        now = {(x, ()) for x in V}
        k = 0
        while now:
            level[k] = sorted(now)
            now = {(x, free + (m,)) for x, free in now for m in moves if not free or m > free[-1]
                   if all(P.move(y, m[0], (m[1],)) in V for y in corners(x, free))}
            k += 1

        def faces(cell):
            x, free = cell
            for k, (a, i) in enumerate(free):
                rest = free[:k] + free[k+1:]
                yield (P.move(x, a, (i,)), rest), (-1)**k
                yield (x, rest), -(-1)**k
    else:
        subsets = P.groups
        chains = [()]
        for c in chains:
            used = {i for s in c for i in s}
            chains += [c + (s,) for s in subsets if not used & set(s)]
        for x in V:
            for cs in product(chains, repeat=P.d):
                out = [x]
                good = True
                for a, c in enumerate(cs):
                    new, last = list(out), out
                    for s in c:
                        last = [P.move(y, a, s) for y in last]
                        new += last
                    out = new
                    if not all(y in V for y in out):
                        good = False
                        break
                if good:
                    level.setdefault(sum(map(len, cs)), []).append((x, cs))

        def faces(cell):
            x, cs = cell
            before = 0
            for a, c in enumerate(cs):
                k = len(c)
                for i in range(k + 1):
                    sign = (-1)**(before + i)
                    if k == 0:
                        break
                    if i == 0:
                        yield (P.move(x, a, c[0]), cs[:a] + (c[1:],) + cs[a+1:]), sign
                    elif i == k:
                        yield (x, cs[:a] + (c[:-1],) + cs[a+1:]), sign
                    else:
                        join = tuple(sorted(c[i-1] + c[i]))
                        yield (x, cs[:a] + (c[:i-1] + (join,) + c[i+1:],) + cs[a+1:]), sign
                before += k
    top = max(level)
    ranks = {0: 0, top + 1: 0}
    for k in range(1, top + 1):
        columns = []
        for cell in level[k]:
            col = {}
            for face, sign in faces(cell):
                col[face] = col.get(face, 0) + sign
            columns.append(col)
        ranks[k] = rank(columns, p)
    betti = [len(level[k]) - ranks[k] - ranks[k+1] for k in range(top + 1)]
    while len(betti) > 1 and betti[-1] == 0:
        betti.pop()
    return betti
