#!/usr/bin/env python3
"""R5 referee check 2: the two extra movers W1, W2 and the controller image (A1, Theorem 2).

Part A (label level, exact integers) on command complexes K with control complex Q,
each triangulated as K0 -> Q0 by a general recipe (loops cut in three, one collar ring
and a cone in every disc).  It checks, for every label combination,
  1. the hypotheses on lambda: simplicial, injective on simplices, injective on
     triangles, locally injective at every vertex, and Q0 a genuine simplicial complex;
  2. the synchronisation test forces W_i = t_i w_{lambda(v_i)}: for every v, c, z the
     equation u_v - t' w_c = s (u_z - w_{lambda z}) has no solution with t', s >= 0
     except v = z, c = lambda(v), t' = s = 1 (no upper bound on s is used, so the
     conclusion holds at every mass);
  3. every label triple that can carry a spur has controller labels that are not a chain
     in Q0, so an open spur image misses the image of Q;
  4. two spur label triples with equal controller labels have anchors with equal image
     under lambda, so the collapse c with c m = lambda r1 is well defined.

Part B (full exact solution sets) for small simplicial K0 -> Q0 with an identification:
  the four-mover solution set of R5_four_exact.py is computed, W1 and W2 are solved for by
  brute force at points of every spur and of registered simplices, and 3, 4 are checked on
  the actual spurs, including equality of image points.

Part C: the literal recipe of A1 (cone each disc of K and Q, then two barycentric
subdivisions of both in parallel) gives genuine simplicial complexes and a map with all
the hypotheses of item 1, on the same list of command complexes.

Usage: python3 -B R5_six_exact.py [A|B|C|all]
"""
import random
import sys
import time
from fractions import Fraction as Fr
from itertools import combinations, product

from R5_four_exact import Machine, NotGeneric, PAIRS, EX, kernel, neg, scaled, ZERO, ONE, faces


# ---------------------------------------------------------------- part A
def command_complexes():
    """name -> (vertices, edges {name:(src,dst,command)}, cells [[(edge,+1/-1),...]])"""
    E = {}
    E['edge a'] = (2, {'e': (0, 1, 'a')}, [])
    E['path a b'] = (3, {'e': (0, 1, 'a'), 'f': (1, 2, 'b')}, [])
    E['path a a'] = (3, {'e': (0, 1, 'a'), 'f': (1, 2, 'a')}, [])
    tri = {'x': (0, 1, 'a'), 'y': (1, 2, 'b'), 'z': (0, 2, 'c')}
    E['triangle a b c'] = (3, tri, [[('x', 1), ('y', 1), ('z', -1)]])
    cyc = {'x': (0, 1, 'a'), 'y': (1, 2, 'a'), 'z': (2, 0, 'a')}
    E['triangle a a a'] = (3, cyc, [[('x', 1), ('y', 1), ('z', 1)]])
    E['three discs on a a a'] = (3, cyc, [[('x', 1), ('y', 1), ('z', 1)], [('y', 1), ('z', 1), ('x', 1)],
                                          [('z', 1), ('x', 1), ('y', 1)]])
    E['two triangles, shared edge'] = (
        4, {'x': (0, 1, 'a'), 'y': (1, 2, 'b'), 'z': (0, 2, 'c'), 'p': (2, 3, 'a'), 'q': (0, 3, 'b')},
        [[('x', 1), ('y', 1), ('z', -1)], [('z', 1), ('p', 1), ('q', -1)]])
    sq = {'x': (0, 1, 'a'), 'y': (1, 3, 'b'), 'u': (0, 2, 'b'), 'v': (2, 3, 'a')}
    E['square a b = b a'] = (4, sq, [[('x', 1), ('y', 1), ('v', -1), ('u', -1)]])
    E['square, four commands'] = (4, {'x': (0, 1, 'a'), 'y': (1, 3, 'b'), 'u': (0, 2, 'c'), 'v': (2, 3, 'd')},
                                  [[('x', 1), ('y', 1), ('v', -1), ('u', -1)]])
    one = {'x': (0, 0, 'a'), 'y': (0, 0, 'b')}
    E['torus'] = (1, one, [[('x', 1), ('y', 1), ('x', -1), ('y', -1)]])
    E['projective plane'] = (1, {'x': (0, 0, 'a')}, [[('x', 1), ('x', 1)]])
    E['disc on one loop'] = (1, {'x': (0, 0, 'a')}, [[('x', 1)]])
    E['disc on a a^-1'] = (2, {'x': (0, 1, 'a')}, [[('x', 1), ('x', -1)]])
    E['dunce hat'] = (1, {'x': (0, 0, 'a')}, [[('x', 1), ('x', 1), ('x', -1)]])
    E['double cover of P2'] = (2, {'x': (0, 1, 'a'), 'y': (1, 0, 'a')},
                               [[('x', 1), ('y', 1)], [('y', 1), ('x', 1)]])
    return E


def triangulate(K):
    """K0, Q0 and the vertex map.  Loops cut in three, collar ring, cone."""
    n, edges, cells = K
    lam, tris, segs = {}, set(), set()
    V = [('v', i) for i in range(n)]
    for v in V:
        lam[v] = ('*',)

    def along(e, sg):
        s, d, c = edges[e]
        pts = [('v', s), ('e', e, 1), ('e', e, 2), ('v', d)]
        img = [('*',), ('c', c, 1), ('c', c, 2), ('*',)]
        for p, q in zip(pts, img):
            assert lam.setdefault(p, q) == q
        return pts[::sg]
    for e in edges:
        p = along(e, 1)
        segs |= {frozenset(x) for x in zip(p, p[1:])}
    for k, walk in enumerate(cells):
        ring = []
        end = None
        for e, sg in walk:
            p = along(e, sg)
            assert end is None or p[0] == end, 'walk is not connected'
            ring += p[:-1]
            end = p[-1]
        assert end == ring[0], 'walk is not closed'
        N = len(ring)
        inner = [('r', k, i) for i in range(N)]
        mid = ('m', k)
        for x in inner+[mid]:
            lam[x] = x
        for i in range(N):
            j = (i+1) % N
            tris |= {frozenset((ring[i], ring[j], inner[i])), frozenset((ring[j], inner[i], inner[j])),
                     frozenset((mid, inner[i], inner[j]))}
    F = {1: [frozenset([x]) for x in lam], 2: set(segs), 3: tris}
    for t in tris:
        F[2] |= {frozenset(c) for c in combinations(t, 2)}
    F = {i: sorted(F[i], key=lambda f: sorted(map(str, f))) for i in F}
    return F, lam, 9*sum(len(w) for w in cells)


def check_lambda(F, lam, expect):
    L = lambda f: frozenset(lam[x] for x in f)
    assert len(F[3]) == expect, 'triangles of K0 are distinct'
    assert all(len(L(f)) == i for i in F for f in F[i]), 'injective on simplices'
    G = {i: sorted({L(f) for f in F[i]}, key=lambda f: sorted(map(str, f))) for i in F}
    assert len(G[3]) == len(F[3]), 'injective on triangles'
    for v in F[1]:
        for i in (2, 3):
            s = [L(f) for f in F[i] if v < f]
            assert len(s) == len(set(s)), 'locally injective'
        # link map injective on vertices as well
        nb = [lam[x] for f in F[2] if v < f for x in f-v]
        assert len(nb) == len(set(nb))
    return G, L


P = 2**61-1


def ray(rng, i):
    r = [rng.randrange(1, P) for _ in range(3)]
    r[i-1] = P
    return tuple(r)


def part_A(seed=1):
    rng = random.Random(seed)
    for name, K in command_complexes().items():
        F, lam, expect = triangulate(K)
        G, L = check_lambda(F, lam, expect)
        u = {f: ray(rng, i) for i in F for f in F[i]}
        w = {c: ray(rng, i) for i in (1, 2) for c in G[i]}
        # 2. synchronisation. Solve u_v - t' w_c = s (u_z - w_{Lz}); coordinate i gives t'=1.
        n = 0
        for i in (1, 2):
            a, b = [k for k in range(3) if k != i-1]
            dz = {z: (u[z][a]-w[L(z)][a], u[z][b]-w[L(z)][b]) for z in F[i]}
            for v in F[i]:
                for c in G[i]:
                    d = (u[v][a]-w[c][a], u[v][b]-w[c][b])
                    assert d != (0, 0)
                    for z in F[i]:
                        e = dz[z]
                        if d[0]*e[1]-d[1]*e[0] == 0:
                            # parallel: only the intended solution
                            assert z == v and c == L(v), 'synchronisation fails'
                        n += 1
        # 3 and 4
        groups = {}
        k12 = k23 = 0
        star = {}
        for e in F[2]:
            for x in e:
                star.setdefault(x, []).append(e)
        for v3 in F[3]:
            sub1 = [frozenset([x]) for x in v3]
            sub2 = [frozenset(c) for c in combinations(v3, 2)]
            for v1 in sub1:
                for v2 in sub2:
                    if not v1 < v2:
                        assert not L(v1) < L(v2)
                        k12 += 1
                        groups.setdefault((1, L(v1), L(v2), L(v3)), set()).add(L(v3))
                for v2 in star[next(iter(v1))]:
                    if not v2 < v3:
                        assert not L(v2) < L(v3)
                        k23 += 1
                        groups.setdefault((2, L(v1), L(v2), L(v3)), set()).add(L(v1))
        assert all(len(x) == 1 for x in groups.values())
        assert len(groups) == k12+k23   # the controller labels even determine the spur labels
        print(f"A {name:28s} K0 {[len(F[i]) for i in F]} Q0 {[len(G[i]) for i in G]} "
              f"sync equations {n} possible spur triples 12:{k12} 23:{k23} all non-chains, collapse consistent", flush=True)


# ---------------------------------------------------------------- part B
SMALL = {
    # facets of K0, identification of vertices (the rest map to themselves)
    'triangle-edge-triangle, tips joined': ([(0, 1, 2), (2, 3), (3, 4, 5)], {5: 0}),
    'two triangles, an edge identified': ([(0, 1, 2), (3, 4, 5), (2, 6), (6, 3)], {4: 0, 5: 1}),
    'tail folded on a triangle': ([(0, 1, 2), (2, 3), (3, 4), (4, 5)], {5: 0, 4: 1}),
}


def part_B(seed=0):
    for name, (facets, ident) in SMALL.items():
        t0 = time.time()
        EX[name] = facets
        L = lambda f: frozenset(ident.get(x, x) for x in f)
        G = faces(facets)
        F = {i+1: G[i] for i in range(3)}
        lam = {x: ident.get(x, x) for f in G[0] for x in f}
        check_lambda(F, lam, len(G[2]))
        tries = 0
        while True:
            try:
                M = Machine(facets, seed+1000*tries)
                break
            except NotGeneric:
                tries += 1
        rng = random.Random(seed+17)
        D = 10007
        Q = [sorted({L(f) for f in g}, key=lambda f: sorted(map(str, f))) for g in G]
        w = {c: tuple(ONE if k == i else Fr(rng.randrange(1, D), D) for k in range(3))
             for i in (0, 1) for c in Q[i]}

        def solve_W(i, v, t):
            """All W with W in U[0,w_c] and t u_v - W in U[0,u_z-w_{Lz}] (brute force)."""
            sol = set()
            if t == 0:
                return {(ZERO,)*3}
            U = scaled(M.u[v], t)
            for c in Q[i]:
                for z in G[i]:
                    d = tuple(a-b for a, b in zip(M.u[z], w[L(z)]))
                    for k in kernel([w[c], d, neg(U)]):
                        assert k[2] != 0, 'w_c parallel to a difference'
                        a, s = k[0]/k[2], k[1]/k[2]
                        if 0 <= a <= 1 and 0 <= s <= 1:
                            sol.add(scaled(w[c], a))
            return sol
        spurs, stray = M.solve()
        assert not stray
        pts = 0
        image = {}
        for p, lab, s, ac in spurs:
            k = ({0, 1, 2}-set(p)).pop()
            end = ac[0][1]
            for b in (ZERO, end/3, end):
                tau = [ZERO]*3
                tau[p[0]], tau[p[1]], tau[k] = s*b, (1-s)*b, 1-b
                h = M.locate(tuple(tau))
                t = tuple(x/h for x in tau)
                W = []
                for i in (0, 1):
                    sol = solve_W(i, lab[i], t[i])
                    want = scaled(w[L(lab[i])], t[i])
                    assert sol == {want}, 'W is not forced'
                    W.append(want)
                m = (t, W[0], W[1], scaled(M.u[lab[2]], t[2]))
                image.setdefault(m, set()).add(L(lab[k]))
                pts += 1
            kind = p
            a, b = (0, 1) if kind == PAIRS[0] else (1, 2)
            assert not L(lab[a]) < L(lab[b]), 'spur image would meet Q'
        assert all(len(x) == 1 for x in image.values())
        # registered points: image depends only on lambda
        reg = {}
        for v1, v2, v3 in product(*[list(g)+[None] for g in G]):
            lab = (v1, v2, v3)
            if lab == (None,)*3 or any(a and b and not a < b for a, b in combinations(lab, 2)):
                continue
            tau = [Fr(j+2) if v else ZERO for j, v in enumerate(lab)]
            tau = tuple(x/sum(tau) for x in tau)
            h = M.locate(tau)
            t = tuple(x/h for x in tau)
            W = [solve_W(i, lab[i], t[i]) if lab[i] else {(ZERO,)*3} for i in (0, 1)]
            assert all(len(x) == 1 for x in W)
            m = (t, *[next(iter(x)) for x in W], scaled(M.u[v3], t[2]) if v3 else (ZERO,)*3)
            key = tuple(L(x) if x else None for x in lab)
            assert reg.setdefault(key, m) == m, 'registered controller pose depends on the state'
            pts += 1
        assert len(set(reg.values())) == len(reg), 'two points of Q share a controller pose'
        print(f"B {name:38s} faces {[len(g) for g in G]} -> {[len(q) for q in Q]} spurs {len(spurs)} "
              f"points with W solved {pts} ok [{time.time()-t0:.0f}s]", flush=True)


# ---------------------------------------------------------------- part C
# A generalised triangulated complex: edges {e: (tail, head)}, triangles
# {t: ((v0,v1,v2), {(i,j): (edge, +1/-1)})} where +1 means the edge runs from v_i to v_j.
def base(K, quotient):
    n, edges, cells = K
    E, T = {}, {}
    nm = (lambda e: ('c', edges[e][2])) if quotient else (lambda e: ('e', e))
    vt = (lambda v: '*') if quotient else (lambda v: ('v', v))
    for e, (s, d, c) in edges.items():
        E[nm(e)] = (vt(s), vt(d))
    for k, w in enumerate(cells):
        m = len(w)
        corner = []
        for e, sg in w:
            s, d, c = edges[e]
            corner.append(vt(s if sg > 0 else d))
        for i in range(m):
            E['s', k, i] = (corner[i], ('m', k))
        for i, (e, sg) in enumerate(w):
            j = (i+1) % m
            T['t', k, i] = ((corner[i], corner[j], ('m', k)),
                            {(0, 1): (nm(e), sg), (0, 2): (('s', k, i), 1), (1, 2): (('s', k, j), 1)})
    V = {vt(v) for v in range(n)} | {('m', k) for k in range(len(cells))}
    return V, E, T


def subdivide(C):
    V, E, T = C
    V2 = {('V', v) for v in V} | {('E', e) for e in E} | {('T', t) for t in T}
    E2, T2 = {}, {}
    for e, (a, b) in E.items():
        E2['h', e, 0] = (('V', a), ('E', e))
        E2['h', e, 1] = (('V', b), ('E', e))
    for t, (vs, es) in T.items():
        for i in range(3):
            E2['vt', t, i] = (('V', vs[i]), ('T', t))
        for ij, (e, sg) in es.items():
            E2['et', t, ij] = (('E', e), ('T', t))
            for end in (0, 1):
                i = ij[end]
                which = end if sg > 0 else 1-end        # which end of the edge is v_i
                T2['f', t, ij, i] = ((('V', vs[i]), ('E', e), ('T', t)),
                                     {(0, 1): (('h', e, which), 1), (0, 2): (('vt', t, i), 1),
                                      (1, 2): (('et', t, ij), 1)})
    return V2, E2, T2


def image_maps(K):
    n, edges, cells = K
    fv = {('v', v): '*' for v in range(n)}
    fv.update({('m', k): ('m', k) for k in range(len(cells))})
    fe = {('e', e): ('c', edges[e][2]) for e in edges}
    for k, w in enumerate(cells):
        for i in range(len(w)):
            fe['s', k, i] = ('s', k, i)
    ft = {('t', k, i): ('t', k, i) for k, w in enumerate(cells) for i in range(len(w))}
    return fv, fe, ft


def lift_maps(C, f):
    V, E, T = C
    fv, fe, ft = f
    gv = {('V', v): ('V', fv[v]) for v in V}
    gv.update({('E', e): ('E', fe[e]) for e in E})
    gv.update({('T', t): ('T', ft[t]) for t in T})
    ge, gt = {}, {}
    for e in E:
        for i in (0, 1):
            ge['h', e, i] = ('h', fe[e], i)
    for t, (vs, es) in T.items():
        for i in range(3):
            ge['vt', t, i] = ('vt', ft[t], i)
        for ij in es:
            ge['et', t, ij] = ('et', ft[t], ij)
            for i in ij:
                gt['f', t, ij, i] = ('f', ft[t], ij, i)
    return gv, ge, gt


def simplicial(C):
    V, E, T = C
    es = [frozenset(x) for x in E.values()]
    ts = [frozenset(vs) for vs, _ in T.values()]
    return (all(len(x) == 2 for x in es) and len(set(es)) == len(es) and
            all(len(x) == 3 for x in ts) and len(set(ts)) == len(ts))


def part_C():
    for name, K in command_complexes().items():
        CK, CQ, f = base(K, False), base(K, True), image_maps(K)
        levels = []
        for _ in range(3):
            levels.append(simplicial(CQ))
            last = (CK, CQ, f)
            f = lift_maps(CK, f)
            CK, CQ = subdivide(CK), subdivide(CQ)
        CK, CQ, f = last                      # after two subdivisions
        assert simplicial(CK) and simplicial(CQ)
        V, E, T = CK
        lam = f[0]
        for e, (a, b) in E.items():           # the map on vertices induces the map on cells
            assert frozenset((lam[a], lam[b])) == frozenset(CQ[1][f[1][e]])
        for t, (vs, _) in T.items():
            assert frozenset(lam[v] for v in vs) == frozenset(CQ[2][f[2][t]][0])
        F = {1: [frozenset([v]) for v in V], 2: [frozenset(x) for x in E.values()],
             3: [frozenset(vs) for vs, _ in T.values()]}
        G, L = check_lambda(F, lam, 36*sum(len(w) for w in K[2]))
        assert [len(G[i]) for i in (1, 2, 3)] == [len(x) for x in CQ]
        print(f"C {name:28s} Q simplicial after 0,1,2 subdivisions: {levels}; "
              f"K0 {[len(F[i]) for i in F]} Q0 {[len(G[i]) for i in G]} hypotheses on lambda hold", flush=True)


if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if what in ('A', 'all'):
        part_A()
    if what in ('B', 'all'):
        part_B()
    if what in ('C', 'all'):
        part_C()
