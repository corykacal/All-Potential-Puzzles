"""Exact cell decomposition of configuration spaces and GF(2) Betti numbers.

A space is a product of factors. Each factor is a regular cell complex (interval, circle or convex polygon arrangement)
with a sample point in the relative interior of each cell. Legality of a product cell is decided at the product of the
sample points. This is exact when every collision predicate is constant on relative interiors, which holds when every
collision boundary is a breakpoint or a cutting line of its factor.
"""
from fractions import Fraction as Fr
import itertools as it


class Factor:
    def __init__(self):
        self.dim = []
        self.facets = []
        self.point = []

    def add(self, d, facets, point):
        self.dim.append(d)
        self.facets.append(list(facets))
        self.point.append(point)
        return len(self.dim) - 1

    def __len__(self):
        return len(self.dim)


def interval(breaks):
    b = sorted(set(Fr(v) for v in breaks))
    F = Factor()
    vs = [F.add(0, [], (v,)) for v in b]
    for i in range(len(b) - 1):
        F.add(1, [vs[i], vs[i + 1]], ((b[i] + b[i + 1]) / 2,))
    return F


def circle(L, breaks):
    L = Fr(L)
    b = sorted(set(Fr(v) % L for v in breaks))
    assert len(b) >= 2
    F = Factor()
    vs = [F.add(0, [], (v,)) for v in b]
    for i in range(len(b)):
        j = (i + 1) % len(b)
        hi = b[j] if j > i else b[j] + L
        F.add(1, [vs[i], vs[j]], (((b[i] + hi) / 2) % L,))
    return F


def point_factor(p):
    F = Factor()
    F.add(0, [], tuple(Fr(v) for v in p))
    return F


def _side(line, p):
    a, b, c = line
    return a * p[0] + b * p[1] - c


def polygon(verts, lines):
    """Arrangement of a convex polygon cut by lines a*x+b*y=c. Vertices given in cyclic order."""
    faces = [[tuple(Fr(v) for v in p) for p in verts]]
    lines = [tuple(Fr(v) for v in l) for l in lines]
    for ln in lines:
        new = []
        for f in faces:
            s = [_side(ln, p) for p in f]
            if all(v >= 0 for v in s) or all(v <= 0 for v in s):
                new.append(f)
                continue
            for sign in (1, -1):
                out = []
                for i in range(len(f)):
                    p, q = f[i], f[(i + 1) % len(f)]
                    sp, sq = sign * s[i], sign * s[(i + 1) % len(f)]
                    if sp >= 0:
                        out.append(p)
                    if (sp > 0 and sq < 0) or (sp < 0 and sq > 0):
                        t = sp / (sp - sq)
                        out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
                ded = []
                for p in out:
                    if not ded or ded[-1] != p:
                        ded.append(p)
                if len(ded) > 1 and ded[0] == ded[-1]:
                    ded.pop()
                new.append(ded)
        faces = new
    allv = sorted(set(p for f in faces for p in f))
    F = Factor()
    vid = {p: F.add(0, [], p) for p in allv}
    eid = {}
    fac = []
    for f in faces:
        bound = []
        for i in range(len(f)):
            p, q = f[i], f[(i + 1) % len(f)]
            on = []
            for r in allv:
                if r == p or r == q:
                    continue
                cross = (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
                if cross != 0:
                    continue
                t = ((r[0] - p[0]) * (q[0] - p[0]) + (r[1] - p[1]) * (q[1] - p[1])) / \
                    ((q[0] - p[0]) ** 2 + (q[1] - p[1]) ** 2)
                if 0 < t < 1:
                    on.append((t, r))
            chain = [p] + [r for _, r in sorted(on)] + [q]
            for u, w in zip(chain, chain[1:]):
                key = frozenset((u, w))
                if key not in eid:
                    eid[key] = F.add(1, [vid[u], vid[w]], ((u[0] + w[0]) / 2, (u[1] + w[1]) / 2))
                bound.append(eid[key])
        cx = sum(p[0] for p in f) / len(f)
        cy = sum(p[1] for p in f) / len(f)
        fac.append((bound, (cx, cy)))
    for bound, c in fac:
        F.add(2, bound, c)
    return F


def legal_cells(factors, legal, order=None):
    """All product cells whose sample point is legal. legal(points) gets a list of factor points."""
    cells = []
    for combo in it.product(*[range(len(f)) for f in factors]):
        pts = [f.point[c] for f, c in zip(factors, combo)]
        if legal(pts):
            cells.append(combo)
    return cells


def rank2(cols):
    piv = {}
    r = 0
    for c in cols:
        while c:
            h = c.bit_length()
            if h in piv:
                c ^= piv[h]
            else:
                piv[h] = c
                r += 1
                break
    return r


def betti(factors, cells, check_closed=True):
    """GF(2) Betti numbers of the subcomplex formed by the given product cells."""
    if not cells:
        return []
    by = {}
    dimof = {}
    for c in cells:
        d = sum(f.dim[i] for f, i in zip(factors, c))
        dimof[c] = d
        by.setdefault(d, []).append(c)
    top = max(by)
    index = {d: {c: k for k, c in enumerate(by.get(d, []))} for d in range(top + 1)}
    ranks = [0] * (top + 2)
    for d in range(1, top + 1):
        cols = []
        ix = index[d - 1]
        for c in by.get(d, []):
            m = 0
            for j, (f, i) in enumerate(zip(factors, c)):
                for g in f.facets[i]:
                    face = c[:j] + (g,) + c[j + 1:]
                    k = ix.get(face)
                    if k is None:
                        if check_closed:
                            raise ValueError("legal set not closed at %r" % (face,))
                        continue
                    m ^= 1 << k
            cols.append(m)
        ranks[d] = rank2(cols)
    b = [len(by.get(d, [])) - ranks[d] - ranks[d + 1] for d in range(top + 1)]
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    return b


def legal_cells_dfs(factors, constraints):
    """constraints: list of (i, j, coll) with coll(point_i, point_j) True on collision; j may be None (unary)."""
    n = len(factors)
    at = [[] for _ in range(n)]
    for i, j, coll in constraints:
        last = i if j is None else max(i, j)
        at[last].append((i, j, coll))
    out = []
    cur = [None] * n

    def rec(k):
        if k == n:
            out.append(tuple(cur))
            return
        f = factors[k]
        for c in range(len(f)):
            cur[k] = c
            ok = True
            for i, j, coll in at[k]:
                if j is None:
                    if coll(factors[i].point[cur[i]]):
                        ok = False
                        break
                elif coll(factors[i].point[cur[i]], factors[j].point[cur[j]]):
                    ok = False
                    break
            if ok:
                rec(k + 1)
        cur[k] = None

    rec(0)
    return out
