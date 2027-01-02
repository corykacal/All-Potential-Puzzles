"""Shape from a circuit alone: m copies, each with a hidden deterministic checker.

Builds the machine of research/universal/shape_from_circuit.md for a small rule R on n switches,
floods the poses reachable from a start pose, and compares the Betti numbers over GF(2) of the
reachable cube complex with those of the component of X(R) that holds the start setting.

A copy's hidden space is the configuration graph G of a checker: the face is typed in one
ternary digit at a time (a trie), then a deterministic run visits the corners of the face and
evaluates the rule at each, halting in ACC or REJ. G is embedded in a cube of bits by a
path code, and the program checks that the Hamming graph of the codes is exactly G, so the
cube complex of one copy's legal bit states is the graph G itself.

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


# ---------- the checker and its configuration graph ----------
class Checker:
    """Configuration graph of the corner checker for rule `rule` (a function on bit tuples).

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
    acc = ch.id[('C', tuple(r), 1, 'ACC')]
    return (tuple(r), (1,) + (0,) * (m - 1), (acc,) + (ch.blank,) * (m - 1))


def run(R, n, m, r, mode="check", everything=False):
    rule = lambda v: v in R
    ch = Checker(rule, n, mode)
    M = Machine(ch, m, n)
    verts = M.all_legal() if everything else M.flood(start_pose(ch, m, r))
    reads = {s[0] for s in verts}
    cells = M.cells(verts)
    b = betti(cells, Machine.facets)
    return {"readings_ok": reads <= set(R), "readings": reads, "betti": b,
            "target": cubical_betti(R, n, r), "poses": len(verts), "cells": len(cells)}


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
        print(f"{name}: dim X(R) = {dim}, checker graph {len(ch.V)} vertices, forest {ch.is_forest()},"
              f" exact embedding {embedding_exact(ch)}")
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
          f"in R {res['readings_ok']}, betti {res['betti']} vs {res['target']}")


if __name__ == "__main__":
    main()
