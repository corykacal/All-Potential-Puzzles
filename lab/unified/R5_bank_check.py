#!/usr/bin/env python3
"""R5 referee check 8: the contact banks of ray_hardware.md as exact solids.

track_dimension.md ("An exception in every dimension") turns a test T = union of convex
polytopes with a common point c into finitely many opposed rod pairs.  Here they are built
in exact rational arithmetic, every field, for
  * all tests of the complete four-mover machine of the smallest nontrivial complex (an edge),
    which is then assembled with the layout of R5_layout_check.py,
  * some harder small tests (three rays, two triangles and a ray, a fan, two tetrahedra with
    an apex that is not zero).
For every field: the patch has interior; its direction e lies in the cone; every vertex of
the swept obstacle Q+[0,20B]e is on the far side of a plane that has the chosen piece of T on
its near side (so T is never obstructed); rods, terminal attachments and backings of the two
sides are separated for every relative displacement of sup norm <= 3; joins have volume.
For random displacements d in [-6,6]^3, many very close to T: d is outside T (independent
membership test) exactly if some field has both rods overlapping in their interiors, with
the explicit common point d/2.  Also max_i-min formula: the depth function f equals the sup
distance to T (linear programs), which gives the constant K = 2 C_0 in the rotation estimate.

Part R: one mover with a two-ray certificate, seven banks placed by the recipe (L from the
proof, R last).  For random rational rotations U /= I of size up to 6/R the translation q is
chosen by linear programs to be as harmless as possible, and then some bank must contain a
pair of rotated rods with an explicit common interior point, in exact arithmetic.  With a
lever arm L far too short the same argument must fail (control).

Part M: the same membership comparison for the real tests U_i - U_j of larger machines from
R5_four_exact.py (fields generated on demand).

Usage: python3 -B R5_bank_check.py [S|R|M|all]
"""
import random
import sys
import time
from fractions import Fraction as Fr
from itertools import combinations, product
from math import gcd
import numpy as np
from scipy.optimize import linprog
from R5_four_exact import EX, PAIRS, make
from R5_layout_check import layout

AX = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
O = (Fr(0),)*3
B = 50
CUBE = 7
rng = random.Random(5)


def add(a, b): return tuple(x+y for x, y in zip(a, b))
def sub(a, b): return tuple(x-y for x, y in zip(a, b))
def mul(s, a): return tuple(s*x for x in a)
def dot(a, b): return sum(x*y for x, y in zip(a, b))
def sup(a): return max(abs(x) for x in a)
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def prim(v):
    d = 1
    for x in v:
        d = d*Fr(x).denominator//gcd(d, Fr(x).denominator)
    w = [int(x*d) for x in v]
    g = gcd(*w)
    return tuple(x//g for x in w)


def normals(V):
    """facets of conv V + [-1,1]^3: list of (w, h) with |w|_1 = 1, h = max of w on V"""
    dirs = {prim(sub(b, a)) for a, b in combinations(V, 2) if a != b} | set(AX)
    out = {}
    for a, b in combinations(sorted(dirs), 2):
        w = cross(a, b)
        if not any(w):
            continue
        w = prim(w)
        for s in (w, tuple(-x for x in w)):
            if s in out:
                continue
            val = [dot(s, v) for v in V]
            h = max(val)
            face = [v for v, x in zip(V, val) if x == h]
            span = [sub(v, face[0]) for v in face[1:]]+[AX[k] for k in range(3) if s[k] == 0]
            if any(any(cross(x, y)) for x, y in combinations(span, 2)):
                n = sum(map(abs, s))
                out[s] = (tuple(Fr(x, n) for x in s), h/n)
    return list(out.values())


def iplane(w, h):
    """integers (W, H) with  w.q >= h  iff  W.q >= H"""
    d = Fr(h).denominator
    for x in w:
        d = d*x.denominator//gcd(d, x.denominator)
    return tuple(int(x*d) for x in w), int(h*d)


WALLS = [(tuple(s*x for x in a), -CUBE) for a in AX for s in (1, -1)]


def vertices(planes):
    """vertices of {q: W.q >= H for all planes}, exact"""
    out = set()
    for (a, h), (b, k), (c, l) in combinations(planes, 3):
        bc = cross(b, c)
        D = dot(a, bc)
        if D == 0:
            continue
        ca, ab = cross(c, a), cross(a, b)
        X = [h*bc[i]+k*ca[i]+l*ab[i] for i in range(3)]
        if D < 0:
            D, X = -D, [-x for x in X]
        if all(w[0]*X[0]+w[1]*X[1]+w[2]*X[2] >= g*D for w, g in planes):
            out.add(tuple(Fr(x, D) for x in X))
    return out


def patches(N):
    """every choice of one normal per piece with a nonempty strict region in the open cube"""
    def rec(i, chosen, planes):
        V = vertices(planes)
        if len(V) < 4:
            return
        q = mul(Fr(1, len(V)), tuple(map(sum, zip(*V))))
        if not (all(dot(w, q) > h for w, h in chosen) and sup(q) < CUBE):
            return                                    # no interior
        if i == len(N):
            yield chosen, sorted(V), q
            return
        for w, h in N[i]:
            yield from rec(i+1, chosen+[(w, h)], planes+[iplane(w, h)])
    yield from rec(0, [], list(WALLS))


def inside(V, d):
    """independent membership test of d in conv V (at most four points, or a flat square)"""
    if len(V) > 4:
        return all(min(v[k] for v in V) <= d[k] <= max(v[k] for v in V) for k in range(3))
    for k in range(1, len(V)+1):                      # Caratheodory: some simplex of vertices
        for S in combinations(V, k):
            E = [sub(v, S[0]) for v in S[1:]]
            x = sub(d, S[0])
            if k == 1:
                if not any(x):
                    return True
            elif k == 2:
                if any(E[0]) and not any(cross(E[0], x)):
                    t = Fr(dot(x, E[0]))/dot(E[0], E[0])
                    if 0 <= t <= 1:
                        return True
            elif k == 3:
                n = cross(*E)
                if any(n) and dot(n, x) == 0:
                    nn = dot(n, n)
                    s, t = Fr(dot(cross(x, E[1]), n))/nn, Fr(dot(cross(E[0], x), n))/nn
                    if s >= 0 and t >= 0 and s+t <= 1:
                        return True
            else:
                D = dot(E[0], cross(E[1], E[2]))
                if D:
                    c = [Fr(dot(x, cross(E[1], E[2])))/D, Fr(dot(E[0], cross(x, E[2])))/D,
                         Fr(dot(E[0], cross(E[1], x)))/D]
                    if min(c) >= 0 and sum(c) <= 1:
                        return True
    return False


def dist_lp(V, d):
    n = len(V)
    A, b = [], []
    for k in range(3):
        for s in (1, -1):
            A.append([s*float(v[k]) for v in V]+[-1])
            b.append(s*float(d[k]))
    r = linprog([0]*n+[1], A_ub=A, b_ub=b, A_eq=[[1]*n+[0]], b_eq=[1], method='highs')
    assert r.status == 0
    return r.fun


def near_points(T, c, n):
    """random displacements: on T, very close to T, and anywhere in the box"""
    for k in range(n):
        if k % 4 == 3:
            yield tuple(Fr(rng.randrange(-6000, 6001), 1000) for _ in range(3))
            continue
        V = rng.choice(T)
        w = [rng.randrange(0, 50)*rng.randrange(2) for _ in V]
        if not any(w):
            w[rng.randrange(len(V))] = 1
        p = tuple(Fr(sum(a*v[i] for a, v in zip(w, V)), sum(w)) for i in range(3))
        size = Fr(1, 10**rng.randrange(0, 9))*(k % 4)
        d = add(p, tuple(size*Fr(rng.randrange(-100, 101), 100)*rng.randrange(2) for _ in range(3)))
        if sup(d) <= 6:
            yield d


def direction(chosen, V, q, c):
    """rational e with w.e > 0 for the chosen normals, horizontal sup norm one"""
    cand = [q]+[add(mul(Fr(1, 4), q), mul(Fr(3, 4), v)) for v in V]      # interior points
    e = max((sub(x, c) for x in cand), key=lambda e: max(abs(e[0]), abs(e[1]))/(sup(e)))
    e = mul(1/max(abs(e[0]), abs(e[1])), e)
    assert all(dot(w, e) > 0 for w, h in chosen) and max(abs(e[0]), abs(e[1])) == 1
    return e


def check_test(name, T, c, samples=200):
    t0 = time.time()
    N = [normals(V) for V in T]
    assert all(inside(V, c) for V in T), 'common point'
    P = list(patches(N))
    fields = []
    for chosen, V, q in P:
        fields.append((chosen, V, direction(chosen, V, q, c)))
    H = 10*B*max(abs(e[2]) for *_, e in fields)+10*B+1
    for chosen, V, e in fields:
        # (1) T never obstructed: a separating plane for each piece
        sweep = V+[add(v, mul(20*B, e)) for v in V]
        for (w, h), Ti in zip(chosen, T):
            assert max(dot(w, s) for s in Ti) <= h <= min(dot(w, x) for x in sweep)
        # (2) the other material of the field
        up = [add(mul(Fr(1, 2), v), mul(t, e)) for v in V for t in (0, 10*B)]
        endu = [add(mul(Fr(1, 2), v), mul(t, e)) for v in V for t in (9*B, 10*B)]
        endu += [(x, y, H) for x, y, _ in endu]
        lo, endl = [mul(-1, x) for x in up], [mul(-1, x) for x in endu]
        k = 0 if abs(e[0]) == 1 else 1
        s = e[k]
        rng_ = lambda X: (min(s*x[k] for x in X), max(s*x[k] for x in X))
        zr = lambda X: (min(x[2] for x in X), max(x[2] for x in X))
        assert rng_(endl)[1]+3 < min(rng_(up)[0], rng_(endu)[0])
        assert rng_(lo)[1]+3 < rng_(endu)[0]
        assert -H+B+3 < min(zr(up)[0], zr(endu)[0]) and H-B-3 > max(zr(lo)[1], zr(endl)[1])
        assert -H+B+3 < H-B
        assert max(sup(x[:2]) for x in up+endu) <= 11*B         # stays in its field
        # (3) joins: terminal part inside the rod, projection inside the backing slab
        assert zr(endu)[1] == H and zr(endl)[0] == -H
    # (4) coverage with an explicit common interior point
    hit = free = 0
    gap = 0
    for d in near_points(T, c, samples):
        member = any(inside(V, d) for V in T)
        phi = [max(dot(w, d)-h for w, h in n) for n in N]
        assert member == (min(phi) <= 0), (name, d)
        block = [f for f in fields if all(dot(w, d) > h for w, h in f[0])]   # d in int Q
        assert bool(block) == (not member), (name, d)
        hit, free = hit+(not member), free+member
        if samples <= 400 and rng.random() < .15:
            true = min(dist_lp(V, d) for V in T)
            gap = max(gap, abs(true-float(max(0, min(phi)))))
    assert gap < 1e-7
    print(f"S {name:34s} pieces {len(T)}, facets {[len(n) for n in N]}, fields {len(fields)}, "
          f"|e_z| <= {float(max(abs(e[2]) for *_, e in fields)):.1f}; {free} displacements in T free, "
          f"{hit} outside blocked; f = distance up to {gap:.0e}; {time.time()-t0:.1f}s", flush=True)
    return len(fields), max(abs(e[2]) for *_, e in fields)


def small_tests():
    M, _ = make(EX['edge'], 0)
    u, (G1, G2, G3) = M.u, M.G
    box = lambda a: [tuple(Fr(0) if k == a else Fr(6*s[(k-a) % 3-1]) for k in range(3))
                     for s in product((1, -1), repeat=2)]
    square = [[tuple(Fr(0) if k == a else Fr(6*(s if (k-a) % 3 == 1 else t)) for k in range(3))
               for s, t in ((1, 1), (1, -1), (-1, 1), (-1, -1))]+[O] for a in range(3)]
    seg = lambda g: [[O, u[v]] for v in g] or [[O]]
    assert len(M.sig) == 1
    F = list(M.sig[0])
    a0 = (Fr(1, 2), Fr(3, 4), Fr(3, 4))
    mn = [tuple(-x for x in u[v]) for v in G2]
    # name, pieces, common point, number of identical banks, (first body, second body)
    return [('U1 against the enclosure', seg(G1), O, 7, (1, 0)), ('U2 against the enclosure', seg(G2), O, 4, (2, 0)),
            ('U3 against the enclosure', [[O]], O, 4, (3, 0)),
            ('C - U1, first coordinate', [square[0]], O, 4, (4, 1)),
            ('C - U2, second coordinate', [square[1]], O, 4, (4, 2)),
            ('C - U3, third coordinate', [square[2]], O, 1, (4, 3)),
            ('C against the enclosure, conv(0,F)', [[O]+F], O, 1, (4, 0)),
            ('C against the enclosure, conv(a,F)', [[a0]+F], a0, 1, (4, 0)),
            ('U1 - U2', [[O, u[v], mn[0]] for v in G1], O, 1, (1, 2)), ('U1 - U3', seg(G1), O, 1, (1, 3)),
            ('U2 - U3', seg(G2), O, 1, (2, 3))]


def part_S():
    print('complete four-mover machine for the edge:')
    banks, sizes, ez = [], [], 0
    for name, T, c, copies, bodies in small_tests():
        n, z = check_test(name, T, c, 240)
        banks, sizes, ez = banks+[bodies]*copies, sizes+[n]*copies, max(ez, z)
    pairs, tight = layout(4, banks, rng, F=sizes, ez=ez)
    print(f'   assembled with the layout of ray_hardware.md: {len(banks)} banks, {sum(sizes)} fields; all {pairs} pairs of '
          f'supporting boxes\n   on different bodies clear in every upright position, all five bodies connected; '
          f'smallest spare clearance {float(tight[0]):.2f}')
    print('harder small tests:')
    M, _ = make(EX['triangle'], 0)
    u, G = M.u, M.G
    m = lambda v: tuple(-x for x in u[v])
    check_test('three rays', [[O, u[v]] for v in G[0]], O, 240)
    w = G[2][0]
    check_test('two triangles and a ray', [[O, u[G[0][0]], m(w)], [O, u[G[0][1]], m(w)], [O, u[G[0][2]]]], O, 240)
    # a nonconvex star-shaped region D (three sectors) in the plane of two directions
    a, b = u[G[0][0]], m(G[1][0])
    fan = [(1, 0), (Fr(1, 3), Fr(1, 9)), (Fr(1, 9), Fr(1, 3)), (0, 1)]
    img = [add(mul(x, a), mul(y, b)) for x, y in fan]
    check_test('nonconvex fan of three triangles', [[O, p, q] for p, q in zip(img, img[1:])], O, 240)
    # two small surface triangles seen from an apex outside the box of masses
    tri = [(Fr(1), Fr(0), Fr(0)), (Fr(0), Fr(1), Fr(0)), (Fr(0), Fr(0), Fr(1)), (Fr(1, 5), Fr(1, 5), Fr(0))]
    ap = (Fr(1, 2), Fr(1, 2), Fr(9, 10))
    check_test('two tetrahedra, apex not zero', [[ap, tri[0], tri[3], tri[2]], [ap, tri[3], tri[1], tri[2]]], ap, 240)


# ------------------------------------------------------------------ rotations
def cayley(w):
    """rational rotation with axis along w and tangent of the half angle |w|"""
    n = 1+dot(w, w)
    K = ((0, -w[2], w[1]), (w[2], 0, -w[0]), (-w[1], w[0], 0))
    K2 = [[sum(K[i][k]*K[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    return [[(1 if i == j else 0)+Fr(2)*(K[i][j]+K2[i][j])/n for j in range(3)] for i in range(3)]


def app(A, x): return tuple(dot(r, x) for r in A)


def part_R(trials=25, weaken=1):
    M, _ = make(EX['edge'], 0)
    T = [[O, M.u[v]] for v in M.G[0]]
    N = [normals(V) for V in T]
    P = list(patches(N))
    fields = [(chosen, V, direction(chosen, V, q, O)) for chosen, V, q in P]
    n = len(fields)
    # first rods relative to the bank origin: the fields stand in a row 100 B apart
    org = [(Fr(100*B*(k-n//2)), Fr(0), Fr(0)) for k in range(n)]
    C0 = max(sup(add(g, mul(-1, add(mul(Fr(1, 2), v), mul(t, e)))))
             for g, (_, V, e) in zip(org, fields) for v in V for t in (0, 10*B))
    K = 2*C0
    hs = range(1, 8)
    b = {h: (Fr(h), Fr(h**2), Fr(h**3)) for h in hs}
    Dst = 0
    for S in combinations(hs, 4):
        for r in S:
            A = np.array([[float(x) for x in sub(b[h], b[r])] for h in S if h != r]).T
            Dst = max(Dst, np.abs(np.linalg.inv(A)).sum(1).max())
    L = Fr(int(36*K*Fr(Dst)*Fr(101, 100))+1)/weaken
    v = {h: mul(L, b[h]) for h in hs}
    o = (Fr(0), Fr(0), L)
    far = max(sup(sub(v[h], o)) for h in hs)+C0
    R = 101*far
    worst, unlocked = None, 0
    for k in range(trials):
        w = [rng.gauss(0, 1) for _ in range(3)]
        if k % 5 == 0:                                # axes close to the plane of the two rays
            x, y = rng.random(), rng.random()
            w = [float(x*p+y*q) for p, q in zip(M.u[M.G[0][0]], M.u[M.G[0][1]])]
        s = rng.choice((1, .1, .001))/float(R)/max(map(abs, w))
        U = cayley([Fr(c*s).limit_denominator(10**30) for c in w])
        E = [[U[i][j]-(i == j) for j in range(3)] for i in range(3)]
        alpha = max(sum(map(abs, r)) for r in E)
        assert 0 < alpha <= 6/R
        shift = {h: app(E, sub(v[h], o)) for h in hs}
        # the translation q that keeps all seven displacements as close to T as possible
        best = None
        for ass in product(range(len(T)), repeat=7):
            A, rhs = [], []
            for j, h in enumerate(hs):
                for i in range(3):
                    for sg in (1, -1):
                        row = [0]*11
                        row[i] = sg
                        row[3+j] = -sg*float(T[ass[j]][1][i])
                        row[10] = -1
                        A.append(row)
                        rhs.append(-sg*float(shift[h][i]))
            r = linprog([0]*10+[1], A_ub=A, b_ub=rhs, bounds=[(-1.2, 1.2)]*3+[(0, 1)]*7+[(0, None)], method='highs')
            if r.status == 0 and (best is None or r.fun < best[0]):
                best = (r.fun, r.x[:3])
        q = tuple(Fr(float(c)) for c in best[1])
        # every bank: depth of its displacement; take the deepest and exhibit the overlap
        top = None
        for h in hs:
            d = add(q, shift[h])
            f = min(max(dot(w_, d)-h_ for w_, h_ in n_) for n_ in N)
            if top is None or f > top[0]:
                top = (f, h, d)
        f, h, d = top
        ratio = float(f/(K*alpha))
        worst = ratio if worst is None else min(worst, ratio)
        if f <= K*alpha:
            unlocked += 1
            continue
        margin = lambda fl: min(dot(w_, d)-h_ for w_, h_ in fl[0])
        j = max(range(n), key=lambda i: margin(fields[i]))
        chosen, V, e = fields[j]
        # common point in the enclosure frame, relative to the field origin: d/2
        y = mul(Fr(1, 2), d)
        assert all(dot(w_, mul(2, y)) > h_ for w_, h_ in chosen) and sup(d) < CUBE   # in int Q/2
        # preimage in the first body: U x = -d/2 - (U-I) g, U^{-1} = transpose
        r = sub(mul(Fr(-1, 2), d), app(E, org[j]))
        x = tuple(sum(U[i][c]*r[i] for i in range(3)) for c in range(3))
        assert all(dot(w_, mul(-2, x)) > h_ for w_, h_ in chosen) and sup(x)*2 < CUBE  # in int -Q/2
        # literal check of the pose: p -> p + q + (U-I)(p-o) sends the rod point to the same place
        p = add(add(v[h], org[j]), x)
        assert add(add(p, q), app(E, sub(p, o))) == add(add(v[h], org[j]), y)
    print(f"R two rays, seven banks of {n} fields, C0 = {float(C0):.0f}, L = {float(L):.3g}, R = {float(R):.3g}: "
          f"{trials-unlocked} of {trials} rotations up to 6/R blocked at the best translation found, by an exact common "
          f"interior point; least depth/(K alpha) = {worst:.3g} (proof needs > 1)", flush=True)
    return unlocked


# ------------------------------------------------------------------ real tests
def part_M():
    for name, seed in (('path', 0), ('circle', 1), ('triangle', 0), ('triangle', 1), ('triangle+tail', 2)):
        M, _ = make(EX[name], seed)
        t0 = time.time()
        for p in PAIRS:
            i, j = p
            T = {tuple(sorted({O, M.u[a]})) for a in M.G[i]} | {tuple(sorted({O, tuple(-x for x in M.u[b])})) for b in M.G[j]}
            for a in M.G[i]:
                for b in M.G[j]:
                    if a < b:
                        for S in M.sig:
                            T.add(tuple(sorted({O}|{sub(mul(x[i], M.u[a]), mul(x[j], M.u[b])) for x in S})))
            T = sorted(T) or [(O,)]
            N = [normals(V) for V in T]
            inn = out = 0
            ds = list(near_points(T, O, 60))
            # displacements of actual label choices, allowed and forbidden
            for _ in range(60):
                if M.G[i] and M.G[j]:
                    a, b = rng.choice(M.G[i]), rng.choice(M.G[j])
                    x = rng.choice(M.sig)
                    k = [rng.randrange(0, 9) for _ in range(3)]
                    if any(k):
                        t = [sum(c*y[z] for c, y in zip(k, x))/sum(k) for z in range(3)]
                        ds.append(sub(mul(t[i], M.u[a]), mul(t[j], M.u[b])))
            for d in ds:
                f = min(max(dot(w, d)-h for w, h in n) for n in N)     # > 0 iff blocked by a field
                assert (f <= 0) == M.in_T(p, d), (name, p, d)
                inn, out = inn+(f <= 0), out+(f > 0)
            print(f"M {name:14s} seed {seed} U{i+1}-U{j+1}: {len(T):4d} pieces, {inn:3d} displacements free, "
                  f"{out:3d} blocked, same answer as the exact label test", flush=True)


if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if what in ('S', 'all'):
        part_S()
    if what in ('R', 'all'):
        assert part_R() == 0
        print('the same with a lever arm 10^7 times too short (must leave rotations unblocked by this argument):')
        assert part_R(10, 10**7) > 0
    if what in ('M', 'all'):
        part_M()
