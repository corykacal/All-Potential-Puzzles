#!/usr/bin/env python3
"""R5 referee check 1: exact zero-trim solution set of the four-mover tests.

Independent of lab/test_fewer_selectors.py.  Everything is built from the
DEFINITION of the tests in fewer_selectors.md, in exact arithmetic:

  U_i = t_i u_v (v a face with i vertices),  C = (t1,t2,t3) on the surface Sigma,
  U_i - U_j in  union over comparable (a,b) of  {x u_a - y u_b : (x,y) in D_ij}
                union the single-colour segments, zero always included,
  D_ij = union over small triangles F of Sigma of conv(0, proj_ij F).

The surface is built explicitly (every small triangle).  The solution set is then
computed for EVERY triple of labels on EVERY small triangle, using only
  (a) the kernel of the 3x4 matrix [u_v, -u_w, -u_a, u_b]  and
  (b) the largest stroke of D_ij on a ray, read off the small triangles.
The claimed structure (registered copy + closed intervals, each attached at one
end to a registered vertex, nothing else) is the thing being tested, not assumed.

With --deep n the tests are also evaluated literally (membership of the displacement in
the union over all comparable pairs and all small triangles) at n random label triples
and at four points of up to n spurs, plus points just off the spur line.

--mutant flat|eps13|eps23 weakens the construction on purpose; the solver must then find
isolated extras or broken intervals (a test of the detector, not of the theorem).

Usage: python3 -B R5_four_exact.py [name ...] [--seeds n] [--deep n] [--mutant kind]
"""
import random
import sys
import time
from bisect import bisect_left, bisect_right
from fractions import Fraction as Fr
from itertools import combinations, product
from math import gcd

PAIRS = ((0, 1), (0, 2), (1, 2))
ZERO, ONE = Fr(0), Fr(1)
MUTANT = None      # 'flat': no height change; 'eps13' / 'eps23': skip that ordering step

EX = {
    'point': [(0,)],
    'two_points': [(0,), (1,)],
    'edge': [(0, 1)],
    'edge+point': [(0, 1), (2,)],
    'path': [(0, 1), (1, 2)],
    'circle': [(0, 1), (1, 2), (0, 2)],
    'triangle': [(0, 1, 2)],
    'triangle+point': [(0, 1, 2), (3,)],
    'triangle+tail': [(0, 1, 2), (2, 3)],
    'two_tri_edge': [(0, 1, 2), (0, 2, 3)],            # = square cut by a diagonal
    'two_tri_vertex': [(0, 1, 2), (2, 3, 4)],
    'two_tri_disjoint': [(0, 1, 2), (3, 4, 5)],
    'square_cone': [(0, 1, 4), (1, 2, 4), (2, 3, 4), (0, 3, 4)],  # filled square, centre 4
    'three_tri_book': [(0, 1, 2), (0, 1, 3), (0, 1, 4)],
    'sphere': list(combinations(range(4), 3)),
}


def faces(facets):
    s = {frozenset(c) for f in facets for k in range(1, len(f)+1) for c in combinations(f, k)}
    return [sorted((v for v in s if len(v) == k), key=sorted) for k in (1, 2, 3)]


def kernel(cols):
    """Basis of the kernel of the matrix with the given columns (exact)."""
    m, n = len(cols[0]), len(cols)
    A = [[Fr(cols[j][i]) for j in range(n)] for i in range(m)]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        d = A[r][c]
        A[r] = [x/d for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x-f*y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
        if r == m:
            break
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        v = [ZERO]*n
        v[f] = ONE
        for i, c in enumerate(piv):
            v[c] = -A[i][f]
        out.append(v)
    return out


def neg(u):
    return tuple(-x for x in u)


class NotGeneric(Exception):
    pass


def records(G, u, pair):
    """All (v,w,s,r,m): forbidden v,w at fraction s is matched by an allowed pair
    at fraction r and total m (actual total normalised to one)."""
    i, j = pair
    allowed = [(a, b) for a in G[i] for b in G[j] if a < b]
    out = []
    for v in G[i]:
        for w in G[j]:
            if v < w:
                continue
            # single colour witnesses, including unmatched labels
            for a in G[i]:
                for k in kernel([u[v], neg(u[w]), neg(u[a])]):
                    if a != v or k[1] != 0:
                        raise NotGeneric('single colour dependence')
            for b in G[j]:
                for k in kernel([u[v], neg(u[w]), u[b]]):
                    if b != w or k[0] != 0:
                        raise NotGeneric('single colour dependence')
            for a, b in allowed:
                K = kernel([u[v], neg(u[w]), neg(u[a]), u[b]])
                if len(K) != 1:
                    raise NotGeneric('rank')
                k = K[0]
                if k[0] < 0 or (k[0] == 0 and k[1] < 0):
                    k = [-x for x in k]
                if k[0] > 0 and k[1] > 0 and k[2] >= 0 and k[3] >= 0:
                    if k[2] == 0 or k[3] == 0:
                        raise NotGeneric('boundary witness')
                    t = k[0]+k[1]
                    s, x, y = k[0]/t, k[2]/t, k[3]/t
                    out.append((v, w, s, x/(x+y), x+y))
    return out


# --- points of the closed triangle are primitive nonnegative integer triples ---
def prim(x):
    g = gcd(*x)
    return tuple(c//g for c in x)


def point(tau):
    d = 1
    for c in tau:
        d = d*c.denominator//gcd(d, c.denominator)
    return prim(tuple(int(c*d) for c in tau))


def bary(x):
    s = sum(x)
    return tuple(Fr(c, s) for c in x)


def bsum(p, x):
    return Fr(x[p[0]]+x[p[1]], sum(x))


def frac(p, x):
    """Fraction of pair p at x, None at the opposite corner."""
    d = x[p[0]]+x[p[1]]
    return Fr(x[p[0]], d) if d else None


def form(p, s):
    f = [0, 0, 0]
    f[p[0]], f[p[1]] = s.denominator-s.numerator, -s.numerator
    return f


def crossing(p, s, q, z):
    """Point of the open triangle with fraction s on pair p and z on pair q."""
    f, g = form(p, s), form(q, z)
    x = (f[1]*g[2]-f[2]*g[1], f[2]*g[0]-f[0]*g[2], f[0]*g[1]-f[1]*g[0])
    if sum(x) < 0:
        x = neg(x)
    return prim(x)


CORNERS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def build(G, u):
    """Heights and explicit small triangles of Sigma, following the note's rules."""
    rec = {p: records(G, u, p) for p in PAIRS}
    act = {p: {} for p in PAIRS}
    riv = {p: set() for p in PAIRS}
    for p in PAIRS:
        for v, w, s, r, m in rec[p]:
            act[p].setdefault(s, []).append((v, w, r, m))
            riv[p].add(r)
        if riv[p] & set(act[p]):
            raise NotGeneric('actual and rival lists meet')
    lines = {p: sorted(set(act[p]) | riv[p]) for p in PAIRS}
    pts = {}
    for p, q in combinations(PAIRS, 2):
        for s in lines[p]:
            for z in lines[q]:
                x = crossing(p, s, q, z)
                assert min(x) > 0
                if x in pts:
                    raise NotGeneric('three concurrent lines')
                pts[x] = {p: s, q: z}
    eps = {}
    P12, P13, P23 = PAIRS

    def m_of(p):
        return [m for *_, m in rec[p]]
    eps[P12] = min([ONE]+m_of(P12))/2
    H = 2*max([ONE]+m_of(P12))/eps[P12]
    lim = [ONE]+m_of(P13)
    for x, d in pts.items():
        if MUTANT != 'eps13' and P13 in d and P12 in d and d[P13] in act[P13] and d[P12] in act[P12]:
            lim += [m*bsum(P13, x)/H for *_, m in act[P13][d[P13]]]
    eps[P13] = min(lim)/2
    lim = [ONE]+m_of(P23)
    for x, d in pts.items():
        if MUTANT != 'eps23' and P23 in d and d[P23] in act[P23]:
            lim += [m*bsum(P23, x)/max(H, 1/eps[P13]) for *_, m in act[P23][d[P23]]]
    eps[P23] = min(lim)/2
    # heights at the arrangement vertices
    hgt = {c: ONE for c in CORNERS}
    for p in PAIRS:
        for z in lines[p]:
            x = [0]*3
            x[p[0]], x[p[1]] = z.numerator, z.denominator-z.numerator
            hgt[tuple(x)] = 1/eps[p] if z in riv[p] else ONE
    for x, d in pts.items():
        hgt[x] = max([H]+[1/eps[p] for p, z in d.items() if z in riv[p]])
    if MUTANT == 'flat':
        hgt = {x: ONE for x in hgt}
    # cut the triangle along all lines
    polys = [list(CORNERS)]
    for p in PAIRS:
        for z in lines[p]:
            f = form(p, z)
            i, j = p
            fi, fj = f[i], f[j]
            new = []
            for P in polys:
                val = [fi*x[i]+fj*x[j] for x in P]
                if min(val) >= 0 or max(val) <= 0:
                    new.append(P)
                    continue
                A, B = [], []
                n = len(P)
                for k in range(n):
                    x, y, a, c = P[k], P[(k+1) % n], val[k], val[(k+1) % n]
                    if a >= 0:
                        A.append(x)
                    if a <= 0:
                        B.append(x)
                    if (a > 0 > c) or (a < 0 < c):
                        q = prim(tuple(abs(c)*xx+abs(a)*yy for xx, yy in zip(x, y)))
                        A.append(q)
                        B.append(q)
                new += [A, B]
            polys = new
    tris = []
    used = set()
    for P in polys:
        used |= set(P)
        for k in range(1, len(P)-1):
            tris.append((P[0], P[k], P[k+1]))
    assert used == set(hgt), 'every polygon corner is a listed vertex and conversely'
    return dict(rec=rec, act=act, riv=riv, eps=eps, H=H, hgt=hgt, tris=tris, pts=pts, lines=lines)


def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))


def sub2(a, b):
    return (a[0]-b[0], a[1]-b[1])


def crs(a, b):
    return a[0]*b[1]-a[1]*b[0]


def in_tri(p, a, b, c):
    """p in the closed (possibly degenerate) plane triangle."""
    d = crs(sub2(b, a), sub2(c, a))
    if d != 0:
        s = [crs(sub2(b, a), sub2(p, a)), crs(sub2(c, b), sub2(p, b)), crs(sub2(a, c), sub2(p, c))]
        return all(x*d >= 0 for x in s)
    for x, y in ((a, b), (b, c), (a, c)):
        e, f = sub2(y, x), sub2(p, x)
        if e == (0, 0):
            if f == (0, 0):
                return True
            continue
        if crs(e, f) == 0:
            k = e[0]*f[0]+e[1]*f[1]
            if 0 <= k <= e[0]*e[0]+e[1]*e[1]:
                return True
    return False


class Machine:
    def __init__(self, facets, seed):
        rng = random.Random(seed)
        self.G = faces(facets)
        D = 10007
        self.u = {}
        for i, g in enumerate(self.G):
            for v in g:
                self.u[v] = tuple(ONE if k == i else Fr(rng.randrange(1, D), D) for k in range(3))
        for t in combinations(self.u.values(), 3):
            if kernel(t):
                raise NotGeneric('dependent triple')
        self.__dict__.update(build(self.G, self.u))
        # Sigma: each small triangle as its scaled corners tau/h
        sc = {x: tuple(c/h for c in bary(x)) for x, h in self.hgt.items()}
        self.sig = [tuple(sc[x] for x in T) for T in self.tris]
        # edges of small triangles lying on fraction lines, and the check that no
        # fraction line meets an open small triangle
        self.seg = {p: {} for p in PAIRS}
        self.top = {p: {} for p in PAIRS}
        fr = {p: {x: frac(p, x) for x in self.hgt} for p in PAIRS}
        bs = {p: {x: bsum(p, x) for x in self.hgt} for p in PAIRS}
        for T in self.tris:
            for p in PAIRS:
                f = [fr[p][x] for x in T]
                g = [c for c in f if c is not None]
                L = self.lines[p]
                if bisect_left(L, max(g)) > bisect_right(L, min(g)):
                    raise AssertionError('a fraction line crosses an open small triangle')
                for (x, a), (y, c) in combinations(list(zip(T, f)), 2):
                    if a is None or c is None or a == c:
                        e = sorted(((bs[p][x], self.hgt[x]), (bs[p][y], self.hgt[y])))
                        self.seg[p].setdefault(c if a is None else a, set()).add(
                            (e[0][0], e[1][0], e[0][1], e[1][1]))
                for x, a in zip(T, f):
                    if a is not None:
                        v = bs[p][x]/self.hgt[x]
                        if v > self.top[p].get(a, ZERO):
                            self.top[p][a] = v

    # ---- the tests, literally ------------------------------------------------
    def in_D(self, p, xy):
        o = (ZERO, ZERO)
        for T in self.sig:
            a, b, c = [(x[p[0]], x[p[1]]) for x in T]
            if in_tri(xy, o, a, b) or in_tri(xy, o, b, c) or in_tri(xy, o, a, c) or in_tri(xy, a, b, c):
                return True
        return False

    def in_T(self, p, d):
        """Is the displacement d (3-vector) in the test for U_i - U_j?"""
        i, j = p
        if not any(d):               # zero is always included, also for empty colours
            return True
        for a in self.G[i]:          # single colour segments [0,u_a]
            for k in kernel([self.u[a], neg(d)]):
                if k[1] != 0 and 0 <= k[0]/k[1] <= 1:
                    return True
        for b in self.G[j]:
            for k in kernel([neg(self.u[b]), neg(d)]):
                if k[1] != 0 and 0 <= k[0]/k[1] <= 1:
                    return True
        for a in self.G[i]:
            for b in self.G[j]:
                if a < b:
                    for k in kernel([self.u[a], neg(self.u[b]), neg(d)]):
                        assert k[2] != 0
                        x, y = k[0]/k[2], k[1]/k[2]
                        if x >= 0 and y >= 0 and self.in_D(p, (x, y)):
                            return True
        return False

    def stroke(self, p, r):
        """Largest x+y in D_ij on the ray of fraction r.  As no fraction line crosses an
        open small triangle, the ray meets each projected triangle in an edge or a corner,
        so the largest value is at a corner of a small triangle."""
        return self.top[p][r]

    def locate(self, tau):
        """Height h at a point, by exact point location in the small triangles."""
        x = point(tau)
        for T in self.tris:
            a, b, c = T
            d = det3(a, b, c)
            w = [det3(x, b, c)*d, det3(a, x, c)*d, det3(a, b, x)*d]
            if min(w) >= 0:
                w = [Fr(q*sum(y)) for q, y in zip(w, T)]      # homogeneous -> affine weights
                return sum(q*self.hgt[y] for q, y in zip(w, T))/sum(w)
        raise AssertionError('not on the triangle')

    def line(self, p, s):
        """The fraction line cut by the small triangles: list of (b0,b1,h0,h1)."""
        out = sorted(self.seg[p][s])
        assert out[0][0] == 0 and out[-1][1] == 1
        assert all(a[1] == b[0] and a[3] == b[2] for a, b in zip(out, out[1:]))
        return out

    def accepted(self, p, s, recs):
        """Accepted closed set on the line for these (r,m) records: list of intervals of b."""
        iv = []
        ln = self.line(p, s)
        for r, m in recs:
            M = self.stroke(p, r)
            for b0, b1, h0, h1 in ln:
                f0, f1 = M*h0-m*b0, M*h1-m*b1        # accept iff m b / h <= M
                if f0 >= 0 and f1 >= 0:
                    iv.append((b0, b1))
                elif f0 >= 0 > f1:
                    iv.append((b0, b0+(b1-b0)*f0/(f0-f1)))
                elif f0 < 0 <= f1:
                    iv.append((b1-(b1-b0)*f1/(f1-f0), b1))
        iv.sort()
        out = []
        for a, b in iv:
            if out and a <= out[-1][1]:
                out[-1] = (out[-1][0], max(b, out[-1][1]))
            else:
                out.append((a, b))
        return out

    def solve(self):
        """Every extra solution.  Returns (spurs, stray) where a spur is
        (kind, labels, fraction, intervals) and stray lists isolated extras."""
        G = self.G
        byfrac = {p: {} for p in PAIRS}
        for p in PAIRS:
            for v, w, s, r, m in self.rec[p]:
                byfrac[p].setdefault((v, w), {}).setdefault(s, []).append((r, m))
        acc = {(p, vw, s): self.accepted(p, s, recs) for p in PAIRS
               for vw, d in byfrac[p].items() for s, recs in d.items()}
        spurs, stray = [], []
        # sides: third mass zero, its label is irrelevant
        for (p, vw, s), ac in acc.items():
            if ac and ac[-1][1] == 1:
                stray.append(('side', p, vw, s))
        # open triangle
        for v1, v2, v3 in product(*G):
            lab = (v1, v2, v3)
            bad = [p for p in PAIRS if not lab[p[0]] < lab[p[1]]]
            if not bad:
                continue
            ds = [byfrac[p].get((lab[p[0]], lab[p[1]]), {}) for p in bad]
            if len(bad) == 1:
                p = bad[0]
                for s in ds[0]:
                    spurs.append((p, lab, s, acc[p, (lab[p[0]], lab[p[1]]), s]))
            else:
                # all bad pairs must hold: intersect the lines
                p, q = bad[0], bad[1]
                for s, rs in ds[0].items():
                    for z, rz in ds[1].items():
                        x = crossing(p, s, q, z)
                        h = self.hgt[x]
                        ok = all(any(m*bsum(a, x)/h <= self.stroke(a, r) for r, m in rr)
                                 for a, rr in ((p, rs), (q, rz)))
                        if ok and len(bad) == 3:
                            k = bad[2]
                            rr = ds[2].get(frac(k, x), [])
                            ok = any(m*bsum(k, x)/h <= self.stroke(k, r) for r, m in rr)
                        if ok:
                            stray.append(('crossing', lab, bad, x))
        return spurs, stray


def make(facets, seed):
    """Draw directions until the finitely many generic conditions hold."""
    tries = 0
    while True:
        try:
            return Machine(facets, seed+1000*tries), tries
        except NotGeneric:
            tries += 1
            if tries > 30:
                raise


def betti(simplices):
    """Betti numbers over GF(2) of a simplicial complex given by all its simplices."""
    by = {}
    for x in simplices:
        by.setdefault(len(x)-1, []).append(x)
    top = max(by)
    rank = {0: 0, top+1: 0}
    for d in range(1, top+1):
        idx = {x: i for i, x in enumerate(by[d-1])}
        piv = {}
        for x in by[d]:
            v = 0
            for y in x:
                v ^= 1 << idx[x-{y}]
            while v:
                h = v.bit_length()
                if h not in piv:
                    piv[h] = v
                    break
                v ^= piv[h]
        rank[d] = len(piv)
    return [len(by[d])-rank[d]-rank[d+1] for d in range(top+1)]


def topology(M, spurs):
    """The solution set as an abstract complex: chains of faces, plus one edge per spur."""
    G = M.G
    S = set()
    for lab in product(*[list(g)+[None] for g in G]):
        c = [x for x in lab if x]
        if c and all(a < b for a, b in zip(c, c[1:])):
            S.add(frozenset(c))
    K = set(S)
    for n, (p, lab, s, ac) in enumerate(spurs):
        k = ({0, 1, 2}-set(p)).pop()
        end = ('end', n)
        S |= {frozenset([end]), frozenset([end, lab[k]])}
    return betti(K), betti(S)


def report(name, seed, deep):
    t0 = time.time()
    M, tries = make(EX[name], seed)
    G = M.G
    if MUTANT:
        # the solver must notice that a weakened construction is wrong
        spurs, stray = M.solve()
        broken = sum(len(ac) != 1 or ac[0][0] != 0 or ac[0][1] == 1 for *_, ac in spurs)
        print(f"MUTANT {MUTANT:6s} {name:17s} seed {seed}: isolated extras {len(stray)}, "
              f"spurs not a single attached interval {broken} of {len(spurs)}", flush=True)
        return
    nrec = [len(M.rec[p]) for p in PAIRS]
    # claimed: D_ij reaches exactly eps_ij on each rival ray
    for p in PAIRS:
        for r in M.riv[p]:
            assert M.stroke(p, r) == M.eps[p], 'stroke limit on a rival ray'
    spurs, stray = M.solve()
    assert not stray, stray[:3]
    kinds = {p: 0 for p in PAIRS}
    for p, lab, s, ac in spurs:
        # exactly one closed interval, starting at b=0, ending strictly before the side
        assert len(ac) == 1 and ac[0][0] == 0 and 0 < ac[0][1] < 1, (p, ac)
        kinds[p] += 1
        k = ({0, 1, 2}-set(p)).pop()
        # the attached end has only mass t_k = 1, label lab[k]: a registered vertex
        assert lab[k] in M.u and len(lab[k]) == k+1
    assert kinds[PAIRS[1]] == 0
    # two spurs with the same bad pair have the same neighbour (unique common label)
    nb = {}
    for p, lab, s, ac in spurs:
        k = ({0, 1, 2}-set(p)).pop()
        nb.setdefault((p, lab[p[0]], lab[p[1]]), set()).add(lab[k])
    assert all(len(x) == 1 for x in nb.values())
    # interiors of different spurs are disjoint: the pose determines labels and fraction
    assert len({(lab, s) for p, lab, s, ac in spurs}) == len(spurs)
    bk, bs = topology(M, spurs)
    assert bk[:len(bs)] == bs[:len(bk)]
    out = f"{name:17s} seed {seed} faces {[len(g) for g in G]} records {nrec} crossings {len(M.pts)} " \
          f"small triangles {len(M.tris)} spurs 12:{kinds[PAIRS[0]]} 13:{kinds[PAIRS[1]]} 23:{kinds[PAIRS[2]]} stray 0 Betti {bs}"
    if deep:
        out += ' | ' + literal(M, spurs, deep, seed)
    print(out, f"[{time.time()-t0:.1f}s, redraws {tries}]", flush=True)


def scaled(u, t):
    return tuple(t*x for x in u)


def literal(M, spurs, n, seed):
    """Literal membership tests (all small triangles, all label pairs) at chosen points."""
    rng = random.Random(seed+5)

    def passes(lab, t):
        for p in PAIRS:
            i, j = p
            ui = scaled(M.u[lab[i]], t[i]) if lab[i] else (ZERO,)*3
            uj = scaled(M.u[lab[j]], t[j]) if lab[j] else (ZERO,)*3
            if not M.in_T(p, tuple(a-b for a, b in zip(ui, uj))):
                return False
        return True
    G = M.G
    c = dict(reg=0, gen=0, spur_in=0, spur_out=0, near=0)
    opts = [list(g)+[None] for g in G]
    for _ in range(n):
        # random label triple, random point of Sigma
        lab = [rng.choice(o) for o in opts]
        if lab == [None]*3:
            continue
        w = [Fr(rng.randrange(1, 50)) if v else ZERO for v in lab]
        tau = tuple(x/sum(w) for x in w)
        h = M.locate(tau)
        t = tuple(x/h for x in tau)
        chain = all(lab[i] is None or lab[j] is None or lab[i] < lab[j] for i, j in PAIRS)
        ok = passes(lab, t)
        if chain:
            assert ok
            c['reg'] += 1
        else:
            # off the finitely many lines this must fail
            lines = any(lab[i] and lab[j] and not lab[i] < lab[j] and
                        tau[i]/(tau[i]+tau[j]) in M.act[i, j] for i, j in PAIRS)
            if not lines:
                assert not ok
                c['gen'] += 1
    for p, lab, s, ac in rng.sample(spurs, min(len(spurs), n)):
        k = ({0, 1, 2}-set(p)).pop()
        end = ac[0][1]
        for b, want, key in ((end/2, True, 'spur_in'), (end, True, 'spur_in'),
                             (end+(1-end)/1000, False, 'spur_out'), ((1+end)/2, False, 'spur_out')):
            tau = [ZERO]*3
            tau[p[0]], tau[p[1]], tau[k] = s*b, (1-s)*b, 1-b
            h = M.locate(tuple(tau))
            assert passes(lab, tuple(x/h for x in tau)) == want
            c[key] += 1
            # step off the line: must fail
            e = Fr(1, 10**9)*b
            tau2 = list(tau)
            tau2[p[0]] += e
            tau2[p[1]] -= e
            if tau2[p[0]]/b not in M.act[p]:
                h = M.locate(tuple(tau2))
                assert not passes(lab, tuple(x/h for x in tau2))
                c['near'] += 1
    return 'literal tests ' + ' '.join(f'{k}:{v}' for k, v in c.items())


if __name__ == '__main__':
    args = sys.argv[1:]
    seeds, deep = 1, 0
    names = []
    while args:
        a = args.pop(0)
        if a == '--seeds':
            seeds = int(args.pop(0))
        elif a == '--deep':
            deep = int(args.pop(0))
        elif a == '--mutant':
            MUTANT = args.pop(0)
        else:
            names.append(a)
    for nm in names or ['point', 'two_points', 'edge', 'edge+point', 'path', 'circle', 'triangle',
                        'triangle+point', 'triangle+tail', 'two_tri_edge']:
        for sd in range(seeds):
            report(nm, sd, deep)
