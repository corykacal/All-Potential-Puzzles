"""Shape from a circuit alone: m copies, each with a hidden deterministic checker.

Builds the machine of research/universal/shape_from_circuit.md for a small rule R on n switches,
floods the poses reachable from a start pose, and compares the Betti numbers over GF(2) of the
reachable cube complex with those of the component of X(R) that holds the start setting.

A copy's hidden space is the code graph Y of the corner checker: codes of 5n+2 bits (typing mask,
face code, Gray counter, status), declared edges that flip one bit (typing a digit, one checker
step). In the note each copy is an inner two-copy machine M1 homotopy equivalent to Y with
contractible fibres; here Y stands for M1 at the outer level, and inner_level checks M1 for n = 1.
PathChecker is the smaller gadget of the first version, kept to make one test fast.

Standard library only. Run: python3 -B shape_from_circuit.py
"""
import itertools as it
from collections import deque

FREE = 2


# ---------- faces of the cube ----------
def corners(F):
    return it.product(*[(0, 1) if c == FREE else (c,) for c in F])


def legal_faces(R, n):
    return [F for F in it.product((0, 1, FREE), repeat=n) if all(v in R for v in corners(F))]


def inside(F, G):  # face F contained in face G
    return all(g == FREE or f == g for f, g in zip(F, G))


def contains(F, x):
    return all(f == FREE or f == b for f, b in zip(F, x))


# ---------- homology over GF(2) ----------
def rank2(rows):
    piv = {}
    r_count = 0
    for r in rows:
        while r:
            h = r.bit_length()
            if h not in piv:
                piv[h] = r
                r_count += 1
                break
            r ^= piv[h]
    return r_count


def betti(cells, facets, dimension=None):
    """cells: list of hashable cells; facets(c) -> list of facet cells; dimension(c) defaults to
    half the number of facets (cubes). Collapse free pairs first."""
    dim = {}
    cof = {c: set() for c in cells}
    fac = {}
    for c in cells:
        fs = facets(c)
        fac[c] = fs
        dim[c] = dimension(c) if dimension else (len(fs) // 2 if fs else 0)
        for f in fs:
            cof[f].add(c)
    alive = set(cells)
    queue = deque(c for c in cells if len(cof[c]) == 1)
    while queue:
        s = queue.popleft()
        if s not in alive or len(cof[s]) != 1:
            continue
        (t,) = tuple(cof[s])
        alive.discard(s)
        alive.discard(t)
        for f in fac[t]:
            cof[f].discard(t)
            if f in alive and len(cof[f]) == 1:
                queue.append(f)
        for f in fac[s]:
            cof[f].discard(s)
            if f in alive and len(cof[f]) == 1:
                queue.append(f)
    top = max((dim[c] for c in alive), default=0)
    levels = [[c for c in alive if dim[c] == d] for d in range(top + 1)]
    rk = [0]
    for d in range(1, top + 1):
        ix = {c: i for i, c in enumerate(levels[d - 1])}
        rk.append(rank2([sum(1 << ix[f] for f in fac[c] if f in ix) for c in levels[d]]))
    rk.append(0)
    b = [len(levels[d]) - rk[d] - rk[d + 1] for d in range(top + 1)]
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    return b


def cubical_betti(R, n, start=None):
    """Betti numbers of X(R), or of its component holding `start`."""
    Fs = legal_faces(R, n)
    if start is not None:
        comp, todo = {start}, [start]
        while todo:
            v = todo.pop()
            for k in range(n):
                w = v[:k] + (1 - v[k],) + v[k + 1:]
                if w in R and w not in comp:
                    comp.add(w)
                    todo.append(w)
        Fs = [F for F in Fs if next(iter(corners(F))) in comp]
    bd = lambda F: [F[:i] + (b,) + F[i + 1:] for i in range(n) if F[i] == FREE for b in (0, 1)]
    return betti(Fs, bd)


# ---------- the checker code graph Y ----------
RUN, ACC, REJ = (0, 0), (0, 1), (1, 0)


def gray(r):
    return r ^ (r >> 1)


def bits(v, n):
    return tuple((v >> k) & 1 for k in range(n))


class Checker:
    """The declared graph Y of the corner checker, inside the cube of codes of q = 5n+2 bits.

    A code is (u, f, t, s): typing mask u (2n bits, 1...10...0), face code f (2n bits, y_k = f[2k],
    z_k = f[2k+1]), Gray counter t (n bits) and status s (2 bits, RUN 00, ACC 01, REJ 10).
    Typing codes have t = 0 and s = RUN: canonical ones (f zero from position l on, l = ones of u)
    and one intermediate per canonical code with l < 2n (f bit l set, u not yet). Checker codes
    have u full. Declared edges: the three typing edges of every canonical code with l < 2n, and
    {c, step(c)} for every checker code c with status RUN. Every declared edge flips one bit.
    mode 'guess' adds a declared edge from START(F) straight to an ACC code for every F."""

    def __init__(self, rule, n, mode="check"):
        self.n, self.rule = n, rule
        N2 = 2 * n
        V = set()
        E = set()
        zt, last = bits(0, n), bits(gray(2 ** n - 1), n)
        for l in range(N2 + 1):
            u = tuple([1] * l + [0] * (N2 - l))
            for fv in range(2 ** l):
                f = bits(fv, l) + (0,) * (N2 - l)
                p = (u, f, zt, RUN)
                V.add(p)
                if l < N2:
                    u1 = tuple([1] * (l + 1) + [0] * (N2 - l - 1))
                    f1 = f[:l] + (1,) + f[l + 1:]
                    mid = (u, f1, zt, RUN)
                    V.add(mid)
                    E.add((p, (u1, f, zt, RUN)))
                    E.add((p, mid))
                    E.add((mid, (u1, f1, zt, RUN)))
        full = (1,) * N2
        for fv in range(2 ** N2):
            f = bits(fv, N2)
            for tv in range(2 ** n):
                t = bits(tv, n)
                for st in (RUN, ACC, REJ):
                    V.add((full, f, t, st))
                c = (full, f, t, RUN)
                E.add((c, self.step(c)))
            if mode == "guess":
                E.add(((full, f, zt, RUN), (full, f, last, ACC)))
        self.V = sorted(V)
        self.id = {v: i for i, v in enumerate(self.V)}
        self.E = sorted({(min(self.id[a], self.id[b]), max(self.id[a], self.id[b])) for a, b in E})
        self.adj = {i: [] for i in range(len(self.V))}
        for (i, j) in self.E:
            self.adj[i].append(j)
            self.adj[j].append(i)
        self.blank = self.id[((0,) * N2, (0,) * N2, zt, RUN)]
        self.mode = mode

    def face(self, f):
        F = []
        for k in range(self.n):
            y, z = f[2 * k], f[2 * k + 1]
            if y > z:
                return None
            F.append(y if y == z else FREE)
        return tuple(F)

    def step(self, c):
        u, f, t, _ = c
        n = self.n
        F = self.face(f)
        if F is None:
            return (u, f, t, REJ)
        v = tuple(f[2 * k] | (t[k] & f[2 * k + 1]) for k in range(n))
        if not self.rule(v):
            return (u, f, t, REJ)
        r = next(r for r in range(2 ** n) if bits(gray(r), n) == t)
        if r == 2 ** n - 1:
            return (u, f, t, ACC)
        return (u, f, bits(gray(r + 1), n), RUN)

    def code(self, i):
        u, f, t, s = self.V[i]
        return u + f + t + s

    def accept_face(self, i):
        u, f, t, s = self.V[i]
        return self.face(f) if s == ACC else None

    def acc_of_point(self, r):
        n = self.n
        f = tuple(b for k in range(n) for b in (r[k], r[k]))
        return self.id[((1,) * (2 * n), f, bits(gray(2 ** n - 1), n), ACC)]

    def component(self, i):
        seen, todo = {i}, [i]
        while todo:
            u = todo.pop()
            for w in self.adj[u]:
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        return seen

    def base_is_tree(self):
        base = self.component(self.blank)
        edges = sum(1 for (i, j) in self.E if i in base)
        return edges == len(base) - 1

    def is_forest(self):
        comps, seen = 0, set()
        for i in range(len(self.V)):
            if i not in seen:
                seen |= self.component(i)
                comps += 1
        return len(self.E) == len(self.V) - comps


def edges_flip_one_bit(ch):
    """Every declared edge of Y is an edge of the cube of codes."""
    return all(sum(a != b for a, b in zip(ch.code(i), ch.code(j))) == 1 for (i, j) in ch.E)


class PathChecker:
    """Smaller gadget of the first version: the configuration graph of a corner checker with ternary
    typing, embedded by a path code (exponential size). Used only to keep a test fast.

    Vertices: ('T', prefix) for typed prefixes of length < n, and ('C', F, k, s) for full faces F,
    corner index k and status s in RUN, ACC, REJ. The full-length trie leaf F is START(F) =
    ('C', F, 0, 'RUN'). mode 'check' is the honest checker, mode 'guess' lets START(F) jump
    straight to ACC for every face (an unverified guess)."""

    def __init__(self, rule, n, mode="check"):
        self.n, self.rule = n, rule
        V, E = [], set()
        for L in range(n):
            for p in it.product((0, 1, FREE), repeat=L):
                V.append(('T', p))
        for F in it.product((0, 1, FREE), repeat=n):
            d = F.count(FREE)
            for k in range(2 ** d):
                V.append(('C', F, k, 'RUN'))
                V.append(('C', F, k, 'REJ'))
            V.append(('C', F, 2 ** d, 'ACC'))
        self.V = V
        self.id = {v: i for i, v in enumerate(V)}
        for L in range(n):
            for p in it.product((0, 1, FREE), repeat=L):
                for dgt in (0, 1, FREE):
                    q = p + (dgt,)
                    child = ('T', q) if L + 1 < n else ('C', q, 0, 'RUN')
                    E.add(self.edge(('T', p), child))
        for v in V:
            if v[0] == 'C' and v[3] == 'RUN':
                E.add(self.edge(v, self.step(v)))
        if mode == "guess":
            for F in it.product((0, 1, FREE), repeat=n):
                E.add(self.edge(('C', F, 0, 'RUN'), ('C', F, 2 ** F.count(FREE), 'ACC')))
        self.E = sorted(E)
        self.adj = {i: [] for i in range(len(V))}
        for (u, w) in self.E:
            self.adj[u].append(w)
            self.adj[w].append(u)
        self.blank = self.id[('T', ())]

    def edge(self, a, b):
        i, j = self.id[a], self.id[b]
        return (min(i, j), max(i, j))

    def corner(self, F, k):
        free = [i for i, c in enumerate(F) if c == FREE]
        x = list(F)
        for j, i in enumerate(free):
            x[i] = (k >> j) & 1
        return tuple(x)

    def step(self, v):
        _, F, k, _s = v
        d = F.count(FREE)
        if not self.rule(self.corner(F, k)):
            return ('C', F, k, 'REJ')
        if k + 1 == 2 ** d:
            return ('C', F, k + 1, 'ACC')
        return ('C', F, k + 1, 'RUN')

    def accept_face(self, i):
        v = self.V[i]
        return v[1] if v[0] == 'C' and v[3] == 'ACC' else None

    def component(self, i):
        seen, todo = {i}, [i]
        while todo:
            u = todo.pop()
            for w in self.adj[u]:
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        return seen

    def codes(self):
        """Path code: each component rooted, a vertex's code is the set of non-root vertices on
        its root path, plus its component number written twice (distance 2 between components)."""
        comp_of, roots = {}, []
        for i in range(len(self.V)):
            if i not in comp_of:
                c = self.component(i)
                for u in c:
                    comp_of[u] = len(roots)
                roots.append(min(c))
        bits = max(1, (len(roots) - 1).bit_length())
        parent = {}
        for r in roots:
            parent[r] = None
            todo = [r]
            while todo:
                u = todo.pop()
                for w in self.adj[u]:
                    if w not in parent:
                        parent[w] = u
                        todo.append(w)
        code = {}
        for i in range(len(self.V)):
            s, u = 0, i
            while parent[u] is not None:
                s |= 1 << u
                u = parent[u]
            cid = comp_of[i]
            tag = 0
            for b in range(bits):
                if (cid >> b) & 1:
                    tag |= 3 << (2 * b)
            code[i] = (tag << len(self.V)) | s
        return code

    def is_forest(self):
        comps, seen = 0, set()
        for i in range(len(self.V)):
            if i not in seen:
                seen |= self.component(i)
                comps += 1
        return len(self.E) == len(self.V) - comps


    def acc_of_point(self, r):
        return self.id[('C', tuple(r), 1, 'ACC')]


def embedding_exact(ch):
    """The Hamming graph on the codes is exactly the configuration graph."""
    code = ch.codes()
    N = len(ch.V)
    E = set(ch.E)
    for i in range(N):
        for j in range(i + 1, N):
            d = bin(code[i] ^ code[j]).count("1")
            if (d == 1) != ((i, j) in E):
                return False
    return True


# ---------- the machine ----------
class Machine:
    """States (x, a, w): x visible, a the active bits, w the checker vertices of the m copies.
    Legal: some copy active; an active copy sits at ACC(F) with x in F; active faces nested in
    index order. Cells: products of a face of the x cube, a face of the a cube and, in each copy,
    a vertex or an edge of the configuration graph."""

    def __init__(self, ch, m, n):
        self.ch, self.m, self.n = ch, m, n
        self.face = [ch.accept_face(i) for i in range(len(ch.V))]

    def legal(self, x, a, w):
        act = [i for i in range(self.m) if a[i]]
        if not act:
            return False
        prev = None
        for i in act:
            F = self.face[w[i]]
            if F is None or not contains(F, x):
                return False
            if prev is not None and not inside(prev, F):
                return False
            prev = F
        return True

    def neighbours(self, s):
        x, a, w = s
        for k in range(self.n):
            yield (x[:k] + (1 - x[k],) + x[k + 1:], a, w)
        for i in range(self.m):
            yield (x, a[:i] + (1 - a[i],) + a[i + 1:], w)
            for u in self.ch.adj[w[i]]:
                yield (x, a, w[:i] + (u,) + w[i + 1:])

    def flood(self, s0):
        seen, todo = {s0}, [s0]
        while todo:
            s = todo.pop()
            for t in self.neighbours(s):
                if t not in seen and self.legal(*t):
                    seen.add(t)
                    todo.append(t)
        return seen

    def all_legal(self):
        N = len(self.ch.V)
        out = set()
        for x in it.product((0, 1), repeat=self.n):
            for a in it.product((0, 1), repeat=self.m):
                if not any(a):
                    continue
                choices = [range(N) if not a[i] else
                           [j for j in range(N) if self.face[j] is not None] for i in range(self.m)]
                for w in it.product(*choices):
                    if self.legal(x, a, w):
                        out.add((x, a, w))
        return out

    def cells(self, verts):
        """All cells with every corner in `verts`. A cell is (xF, aF, wC) with wC[i] either
        ('v', j) or ('e', j, k) with j < k an edge of the configuration graph."""
        out = []
        for s in verts:
            x, a, w = s
            # directions upward from the lowest corner s
            dirs = [('x', k) for k in range(self.n) if x[k] == 0]
            dirs += [('a', i) for i in range(self.m) if a[i] == 0]
            dirs += [('w', i, u) for i in range(self.m) for u in self.ch.adj[w[i]] if u > w[i]]
            base = (tuple(x), tuple(a), tuple(('v', j) for j in w))
            level = [(base, -1)]
            out.append(base)
            while level:
                nxt = []
                for cell, last in level:
                    for di in range(last + 1, len(dirs)):
                        d = dirs[di]
                        c = self.extend(cell, d)
                        if c is not None and all(t in verts for t in self.cell_corners(c)):
                            out.append(c)
                            nxt.append((c, di))
                level = nxt
        return out

    @staticmethod
    def extend(cell, d):
        xF, aF, wC = cell
        if d[0] == 'x':
            return (xF[:d[1]] + (FREE,) + xF[d[1] + 1:], aF, wC)
        if d[0] == 'a':
            return (xF, aF[:d[1]] + (FREE,) + aF[d[1] + 1:], wC)
        i, u = d[1], d[2]
        if wC[i][0] != 'v':
            return None
        return (xF, aF, wC[:i] + (('e', wC[i][1], u),) + wC[i + 1:])

    @staticmethod
    def cell_corners(cell):
        xF, aF, wC = cell
        ws = [(c[1],) if c[0] == 'v' else (c[1], c[2]) for c in wC]
        for x in corners(xF):
            for a in corners(aF):
                for w in it.product(*ws):
                    yield (tuple(x), tuple(a), tuple(w))

    @staticmethod
    def facets(cell):
        xF, aF, wC = cell
        out = []
        for k, c in enumerate(xF):
            if c == FREE:
                out += [(xF[:k] + (b,) + xF[k + 1:], aF, wC) for b in (0, 1)]
        for k, c in enumerate(aF):
            if c == FREE:
                out += [(xF, aF[:k] + (b,) + aF[k + 1:], wC) for b in (0, 1)]
        for k, c in enumerate(wC):
            if c[0] == 'e':
                out += [(xF, aF, wC[:k] + (('v', j),) + wC[k + 1:]) for j in (c[1], c[2])]
        return out


def start_pose(ch, m, r):
    """x = r, copy 0 active at ACC({r}), the other copies blank and inactive."""
    acc = ch.acc_of_point(r)
    return (tuple(r), (1,) + (0,) * (m - 1), (acc,) + (ch.blank,) * (m - 1))


def run(R, n, m, r, mode="check", everything=False, gadget=None):
    rule = lambda v: v in R
    ch = (gadget or Checker)(rule, n, mode)
    M = Machine(ch, m, n)
    if everything:
        verts = M.all_legal()
        comps, seen = 0, set()
        for s0 in verts:
            if s0 not in seen:
                comps += 1
                seen |= M.flood(s0)
        return {"readings_ok": {s[0] for s in verts} <= set(R), "readings": {s[0] for s in verts},
                "betti": [comps], "target": cubical_betti(R, n, r), "poses": len(verts), "cells": None}
    verts = M.flood(start_pose(ch, m, r))
    reads = {s[0] for s in verts}
    cells = M.cells(verts)
    b = betti(cells, Machine.facets)
    return {"readings_ok": reads <= set(R), "readings": reads, "betti": b,
            "target": cubical_betti(R, n, r), "poses": len(verts), "cells": len(cells)}


# ---------- the inner level: two stored copies over the code graph Y ----------
def inner_level(R, n):
    """Theorem A at the inner level: visible bits are the q code bits, two copies, and each copy a
    contractible gadget (a star: blank centre, one leaf per declared vertex or edge of Y) whose
    accepting leaves are pairwise apart, as for stored faces with duplicates. Returns the Betti
    numbers of the cube complex of all legal states and of Y, and whether every fibre over a vertex
    of Y is connected."""
    ch = Checker(lambda v: v in R, n)
    NV = len(ch.V)
    faces = [frozenset([i]) for i in range(NV)] + [frozenset(e) for e in ch.E]
    centre = len(faces)
    star_adj = {centre: list(range(len(faces)))}
    for k in range(len(faces)):
        star_adj[k] = [centre]
    codes = [ch.code(i) for i in range(NV)]
    ham = {i: [] for i in range(NV)}
    index = {codes[i]: i for i in range(NV)}
    for i in range(NV):
        for k in range(len(codes[i])):
            c = codes[i][:k] + (1 - codes[i][k],) + codes[i][k + 1:]
            if c in index:
                ham[i].append(index[c])

    def legal(x, a, w):
        if not any(a):
            return False
        if any(w[i] == centre for i in range(2) if a[i]):
            return False
        act = [faces[w[i]] for i in range(2) if a[i]]
        if any(x not in F for F in act):
            return False
        return len(act) < 2 or act[0] <= act[1]

    states = set()
    for x in range(NV):
        for a in ((1, 0), (0, 1), (1, 1)):
            opts = [range(centre + 1) if not a[i] else range(len(faces)) for i in range(2)]
            for w in it.product(*opts):
                if legal(x, a, w):
                    states.add((x, a, w))
    cells = []
    for (x, a, w) in states:
        dirs = [('x', y) for y in ham[x] if y > x]
        dirs += [('a', i) for i in range(2) if a[i] == 0]
        dirs += [('w', i, v) for i in range(2) for v in star_adj[w[i]] if v > w[i]]
        base = (('v', x), a, (('v', w[0]), ('v', w[1])))
        cells.append(base)
        level = [(base, -1)]
        while level:
            nxt = []
            for cell, last in level:
                for di in range(last + 1, len(dirs)):
                    c = _inner_extend(cell, dirs[di])
                    if c is not None and all(legal(*t) for t in _inner_corners(c)):
                        cells.append(c)
                        nxt.append((c, di))
            level = nxt
    b = betti(cells, _inner_facets)
    comps = len(ch.E) and None
    seen, comps = set(), 0
    for i in range(NV):
        if i not in seen:
            seen |= ch.component(i)
            comps += 1
    target = [comps, len(ch.E) - NV + comps]
    while len(target) > 1 and target[-1] == 0:
        target.pop()
    fib_ok = True
    for x in range(NV):
        fib = {s for s in states if s[0] == x}
        s0 = next(iter(fib))
        seen, todo = {s0}, [s0]
        while todo:
            (_, a, w) = todo.pop()
            for i in range(2):
                for nb in [(x, a[:i] + (1 - a[i],) + a[i + 1:], w)] + \
                        [(x, a, w[:i] + (v,) + w[i + 1:]) for v in star_adj[w[i]]]:
                    if nb in fib and nb not in seen:
                        seen.add(nb)
                        todo.append(nb)
        fib_ok = fib_ok and seen == fib
    return {"betti": b, "target": target, "states": len(states), "cells": len(cells), "fibres": fib_ok}


def _inner_extend(cell, d):
    x, a, w = cell
    if d[0] == 'x':
        return None if x[0] != 'v' else (('e', x[1], d[1]), a, w)
    if d[0] == 'a':
        return (x, a[:d[1]] + (FREE,) + a[d[1] + 1:], w)
    i = d[1]
    if w[i][0] != 'v':
        return None
    return (x, a, w[:i] + (('e', w[i][1], d[2]),) + w[i + 1:])


def _inner_corners(cell):
    x, a, w = cell
    xs = (x[1],) if x[0] == 'v' else (x[1], x[2])
    ws = [(c[1],) if c[0] == 'v' else (c[1], c[2]) for c in w]
    for xv in xs:
        for av in corners(a):
            for wv in it.product(*ws):
                yield (xv, tuple(av), tuple(wv))


def _inner_facets(cell):
    x, a, w = cell
    out = []
    if x[0] == 'e':
        out += [(('v', j), a, w) for j in (x[1], x[2])]
    for k, c in enumerate(a):
        if c == FREE:
            out += [(x, a[:k] + (b,) + a[k + 1:], w) for b in (0, 1)]
    for k, c in enumerate(w):
        if c[0] == 'e':
            out += [(x, a, w[:k] + (('v', j),) + w[k + 1:]) for j in (c[1], c[2])]
    return out


def fibres_connected(R, n, m, r):
    ch = Checker(lambda v: v in R, n)
    M = Machine(ch, m, n)
    verts = M.flood(start_pose(ch, m, r))
    for x in {s[0] for s in verts}:
        fib = {s for s in verts if s[0] == x}
        s0 = next(iter(fib))
        seen, todo = {s0}, [s0]
        while todo:
            s = todo.pop()
            for t in M.neighbours(s):
                if t in fib and t not in seen and t[0] == x:
                    seen.add(t)
                    todo.append(t)
        if seen != fib:
            return False
    return True


RULES = {
    "path of three (n=2)": ({(0, 0), (0, 1), (1, 0)}, 2),
    "two points (n=2)": ({(0, 0), (1, 1)}, 2),
    "full square (n=2)": ({(0, 0), (0, 1), (1, 0), (1, 1)}, 2),
    "hexagon with a hole (n=3)": ({(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (0, 1, 1), (0, 0, 1)}, 3),
}


def main():
    for name, (R, n) in RULES.items():
        r = min(R)
        dim = max(F.count(FREE) for F in legal_faces(R, n))
        ch = Checker(lambda v: v in R, n)
        print(f"{name}: dim X(R) = {dim}, code graph Y {len(ch.V)} vertices, base a tree {ch.base_is_tree()},"
              f" edges flip one bit {edges_flip_one_bit(ch)}")
        for m in sorted({max(2, dim + 1), dim + 1}):
            if m < 1:
                continue
            res = run(R, n, m, r)
            print(f"  m={m}: poses {res['poses']}, cells {res['cells']}, readings in R {res['readings_ok']},"
                  f" betti {res['betti']} vs X(R) component {res['target']}")
    R, n = RULES["full square (n=2)"]
    res = run(R, n, 2, (0, 0))
    print(f"control, full square with m=2: betti {res['betti']} vs {res['target']}")
    R, n = RULES["path of three (n=2)"]
    res = run(R, n, 2, (0, 0), mode="guess")
    print(f"control, path of three, checker replaced by a guess: readings {sorted(res['readings'])}, "
          f"in R {res['readings_ok']}, betti {res['betti']} vs {res['target']}")
    res = run(R, n, 2, (0, 0), everything=True)
    print(f"control, path of three, all legal poses counted: readings {sorted(res['readings'])}, "
          f"in R {res['readings_ok']}, components {res['betti'][0]} vs {res['target']}")
    for name, R1 in (("R = {0}", {(0,)}), ("R = {0, 1}", {(0,), (1,)})):
        res = inner_level(R1, 1)
        print(f"inner level, n=1, {name}: states {res['states']}, cells {res['cells']}, betti {res['betti']}"
              f" vs Y {res['target']}, fibres connected {res['fibres']}")


if __name__ == "__main__":
    main()
