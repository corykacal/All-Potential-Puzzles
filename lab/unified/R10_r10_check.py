"""R10 referee checks for research/universal/compact_compiler.md.  Independent of the author's scripts.
Single process.  Writes nothing to disk.  Usage:

  python3 -B R10/r10_check.py reduced     # unsplit machine with gate bits, inactive data collapsed (Lemma C):
                                          #   n=2 all 15 sets (several variants), n=3 all 255 sets, controls,
                                          #   registered-move distances                           (~4 min)
  python3 -B R10/r10_check.py direct      # full split 3-CNF with gate bits, direct cubical complex (C helper):
                                          #   n=1 m=2 all sets and variants; dim-0 sets at n=2,3 with m=1 (~10 min)
  python3 -B R10/r10_check.py euler       # Euler characteristic of very large full machines (count only)
  python3 -B R10/r10_check.py split       # Lemma 1: counterexamples with repeated variables, random tests
  python3 -B R10/r10_check.py qmk         # homology of the posets Q(m,k)
  python3 -B R10/r10_check.py torus       # gadget of the complexity obstruction

The direct and euler modes need the C helper:  gcc -O2 -o /tmp/r10/r10_faces R10/r10_faces.c
(or set R10_FACES_BIN).
"""
import sys
import os
import time
import random
import itertools as it
from collections import deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from R10_r10_lib import (build_machine, split_clauses, cnf_for_legality, var_order, legal_faces,
                     cube_faces_of_set, betti, face_circuit, theorem1_circuit, normalize, Circuit,
                     AND, OR, NAND, XOR, XNOR, ANDN, NOTU)
from R10_r10_reduced import Reduced, reading_fibres, fibre_facets, fibre_dim
from R10_r10_cw import betti_generic, check_boundary_squared


def subsets(n):
    V = list(it.product((0, 1), repeat=n))
    for k in range(1, 1 << len(V)):
        yield {v for i, v in enumerate(V) if k >> i & 1}


def target(R, n, maxdim=None):
    Fs = [(fm, v) for fm, v in cube_faces_of_set(R, n) if maxdim is None or bin(fm).count("1") <= maxdim]
    XF = {tuple(2 if fm >> k & 1 else (v >> k & 1) for k in range(n)) for fm, v in Fs}
    return Fs, XF


def dimR(R, n):
    return max(bin(fm).count("1") for fm, v in cube_faces_of_set(R, n))


# ---------------------------------------------------------------- reduced machine
def run_reduced(R, n, m, gates, out, enc="tt", maxdim=None):
    C, N, lay = build_machine(n, m, gates, out, enc=enc)
    red = Reduced(C, lay, n)
    cells = red.cells_fast()
    b = betti_generic(cells, Reduced.facets, Reduced.dimf)
    Fs, XF = target(R, n, maxdim)
    xr = betti(Fs, True, n)[:2]
    fib = reading_fibres(cells, n)
    image_ok = set(fib) == XF
    contr = all(betti_generic(fib[c], fibre_facets, fibre_dim)[2] == 1 for c in fib)
    dd = check_boundary_squared(cells[:3000], Reduced.facets)
    return dict(guarded=red.guarded, locked=red.locked, homology=(b[0] == xr[0] and b[1] == xr[1]),
                image=image_ok, fibres=contr, dd=dd, cells=len(cells), b=b[:2], xr=xr, red=red, cl=cells)


def registered_distances(cells):
    verts = [c for c in cells if Reduced.dimf(c) == 0]
    adj = {v: [] for v in verts}
    for c in cells:
        if Reduced.dimf(c) == 1:
            a, b = [f for f, s in Reduced.facets(c)]
            cost = 1 if 2 in c[0] else 0
            adj[a].append((b, cost))
            adj[b].append((a, cost))
    readings = sorted({v[0] for v in verts})
    D = {}
    for r in readings:
        dist = {}
        dq = deque()
        for v in verts:
            if v[0] == r:
                dist[v] = 0
                dq.append(v)
        while dq:
            u = dq.popleft()
            for w, c in adj[u]:
                nd = dist[u] + c
                if w not in dist or nd < dist[w]:
                    dist[w] = nd
                    (dq.appendleft if c == 0 else dq.append)(w)
        for r2 in readings:
            ds = [dist[v] for v in verts if v[0] == r2 and v in dist]
            D[r, r2] = min(ds) if ds else None
    return readings, D


def graph_distances(R, n):
    D = {}
    for r in R:
        dist = {r: 0}
        dq = deque([r])
        while dq:
            u = dq.popleft()
            for k in range(n):
                w = u[:k] + (1 - u[k],) + u[k + 1:]
                if w in R and w not in dist:
                    dist[w] = dist[u] + 1
                    dq.append(w)
        for r2 in R:
            D[r, r2] = dist.get(r2)
    return D


def sweep(label, n, mfun, circ, enc="tt", maxdim=None, Rs=None, distances=False):
    t0 = time.time()
    agg, cnt, maxc, fails = {}, 0, 0, []
    keys = ('guarded', 'locked', 'homology', 'image', 'fibres', 'dd') + (('distances',) if distances else ())
    for R in (Rs if Rs is not None else subsets(n)):
        g, o = circ(R, n)
        r = run_reduced(R, n, mfun(R), g, o, enc=enc, maxdim=maxdim)
        if distances:
            rd, D = registered_distances(r['cl'])
            G = graph_distances(R, n)
            r['distances'] = set(rd) == set(R) and all(D[a, b] == G[a, b] for a in rd for b in rd)
        cnt += 1
        maxc = max(maxc, r['cells'])
        for k in keys:
            agg[k] = agg.get(k, True) and r[k]
        if not all(r[k] for k in keys):
            fails.append((sorted(R), r['b'], r['xr'], {k: r[k] for k in keys}))
    print(f"{label}: {cnt} sets; all pass: " + ", ".join(f"{k}={agg[k]}" for k in keys)
          + f"; max cells {maxc}; {time.time() - t0:.0f}s", flush=True)
    for f in fails[:4]:
        print("     fail:", f)
    return fails


def mode_reduced():
    full2 = set(it.product((0, 1), repeat=2))
    full3 = set(it.product((0, 1), repeat=3))
    print("Reduced machine = unsplit machine M with stored gate bits and duplicates; data of inactive copies collapsed.")
    print("Each line: hypotheses of Lemma C (guarded, locked), Betti numbers over GF(2) and Q equal to those of the")
    print("target complex, image of the reading map = target, every point fibre of the reading map collapses to a")
    print("point, boundary squared zero.\n")
    sweep("n=2, face circuit D, m=dim+1", 2, lambda R: dimR(R, 2) + 1, lambda R, n: face_circuit(R, n), distances=True)
    sweep("n=2, face circuit D, m=dim+2", 2, lambda R: dimR(R, 2) + 2, lambda R, n: face_circuit(R, n))
    sweep("n=2, face circuit D with repeated-input gates, m=dim+1", 2, lambda R: dimR(R, 2) + 1,
          lambda R, n: face_circuit(R, n, nasty=True))
    sweep("n=2, face circuit D, merged gate clauses, m=dim+1", 2, lambda R: dimR(R, 2) + 1,
          lambda R, n: face_circuit(R, n), enc="merge")
    sweep("n=2, Theorem 1 circuit D = C(y) C(z) at-most-one-free, m=2, target = move graph", 2, lambda R: 2,
          theorem1_circuit, maxdim=1, distances=True)
    sweep("n=3, face circuit D, m=dim+1, all 255 sets", 3, lambda R: dimR(R, 3) + 1,
          lambda R, n: face_circuit(R, n), distances=True)
    sweep("n=3, Theorem 1 circuit D, m=2, target = move graph, all 255 sets", 3, lambda R: 2, theorem1_circuit,
          maxdim=1, distances=True)
    print("\nControls that must fail:")
    sweep("n=2, face circuit D, m=dim (one copy too few)", 2, lambda R: max(1, dimR(R, 2)),
          lambda R, n: face_circuit(R, n), Rs=[full2, {(0, 0), (0, 1)}, {(0, 0), (0, 1), (1, 0)}])
    sweep("n=3, face circuit D, m=dim (full cube with 3 copies)", 3, lambda R: 3, lambda R, n: face_circuit(R, n),
          Rs=[full3])
    # ordinary (non-copied) gate bits: C(x) computed directly on x, author's control 4 rebuilt
    C = [[(0, 1), (1, 1)]] + [[(0, 1 - p), (1, 1 - q), (2, p ^ q)] for p in (0, 1) for q in (0, 1)]
    cells = legal_faces(cnf_for_legality(C), 3, [0, 1, 2])
    R = {(0, 1), (1, 0), (1, 1)}
    print("ordinary gate bit on x (x0 or x1, stored XOR):", betti(cells, True, 3)[:2], "target",
          betti(cube_faces_of_set(R, 2), True, 2)[:2])


# ---------------------------------------------------------------- direct (split 3-CNF)
def split_shared_pairs(C, N, lay):
    """Pairwise containment clauses of copies i<j share one split variable u_ij."""
    a_ids = {cp['a'] for cp in lay['cps']}
    shared, rest, out = {}, [], []
    for cl in C:
        nc = normalize(cl)
        if nc is None:
            continue
        neg_a = [v for v, s in nc if v in a_ids and s == 0]
        if len(nc) == 4 and len(neg_a) == 2:
            key = tuple(sorted(neg_a))
            if key not in shared:
                shared[key] = N
                out.append([(key[0], 0), (key[1], 0), (N, 1)])
                N += 1
            out.append([(shared[key], 0)] + [(v, s) for v, s in nc if v not in key])
        else:
            rest.append(cl)
    S, N = split_clauses(rest, N)
    return out + S, N


def direct(R, n, m, g, o, enc="tt", normalize_first=True, order="given", seed=0, shared=False):
    from R10_r10_cdrive import c_betti
    C, N, lay = build_machine(n, m, g, o, enc=enc)
    if shared:
        S, N2 = split_shared_pairs(C, N, lay)
    else:
        S, N2 = split_clauses(C, N, normalize_first=normalize_first, order=order, rng=random.Random(seed))
    assert all(len(c) <= 3 for c in S)
    L = cnf_for_legality(S)
    vo = var_order(L, N2, lay['x'])

    def cb(forced=None):
        for lc in (22, 24, 26, 27):
            try:
                return c_betti(L, N2, vo, forced=forced, logcap=lc)
            except RuntimeError:
                if lc == 27:
                    raise
    ncells, ncore, b2, bq, _ = cb()
    XR = set(cube_faces_of_set(R, n))
    xr = betti(list(XR), True, n)[:2]
    fib_ok = True
    for F in it.product((0, 1, 2), repeat=n):
        fm = sum(1 << k for k in range(n) if F[k] == 2)
        val = sum(1 << k for k in range(n) if F[k] == 1)
        forced = {v: F[k] for k, v in enumerate(lay['x'])}
        nc, core = cb(forced)[:2]
        fib_ok &= (core == 1) if (fm, val) in XR else (nc == 0)
    ok = b2 == xr[0] and bq == xr[1] and fib_ok
    return dict(vars=N2, clauses=len(L), cells=ncells, core=ncore, b2=b2, bq=bq, target=xr, fibres=fib_ok, ok=ok)


def mode_direct():
    print("Full machine as a 3-CNF (gate bits, duplicates, activity bits, containment, clause splitting).")
    print("Cubical complex enumerated exactly, collapsed, Betti numbers over GF(2) and Q of the core; fibres of the")
    print("reading map over every face of the x-cube: collapse to a point over legal faces, empty otherwise.\n")
    t0 = time.time()
    variants = [("truth-table gate clauses", {}, False), ("merged gate clauses", {"enc": "merge"}, False),
                ("extra repeated-input gates", {}, True),
                ("raw split without normalisation, given order", {"normalize_first": False}, False),
                ("raw split, reversed literal order", {"normalize_first": False, "order": "reversed"}, False),
                ("raw split, random literal order", {"normalize_first": False, "order": "random", "seed": 1}, False),
                ("one shared split variable per pair", {"shared": True}, False)]
    for R in [{(0,)}, {(1,)}, {(0,), (1,)}]:
        for label, kw, nasty in variants:
            if "raw split" in label and R != {(0,)}:
                continue            # raw splits of R={1} exceed 10^8 cells; R={0} has the repeated-input gate NAND(z,z)
            g, o = face_circuit(R, 1, nasty=nasty)
            r = direct(R, 1, 2, g, o, **kw)
            print(f"n=1 m=2 R={sorted(R)} {label}: gates={len(g)}", r, flush=True)
    # dimension-0 sets with one copy (Theorem 2 allows m = dim+1 = 1): nontrivial H_0
    R = {(0, 0), (1, 1)}
    g, o = face_circuit(R, 2)
    print(f"n=2 m=1 R={sorted(R)} gates={len(g)}", direct(R, 2, 1, g, o), flush=True)
    # n=3, the four even-weight points; D = [y=z] and even(y), 8 gates, merged gate clauses (C helper needs <= 64 vars)
    R = {(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)}
    c = Circuit()
    IMP = (1, 1, 0, 1)                       # u -> w
    eq = c.g(AND, c.g(AND, c.g(IMP, ('z', 0), ('y', 0)), c.g(IMP, ('z', 1), ('y', 1))), c.g(IMP, ('z', 2), ('y', 2)))
    ev = c.g(XNOR, c.g(XOR, ('y', 0), ('y', 1)), ('y', 2))
    out = c.g(AND, eq, ev)
    print(f"n=3 m=1 R=even-weight points gates={len(c.gates)}", direct(R, 3, 1, c.gates, out, enc="merge"), flush=True)
    R = {(0, 0), (0, 1), (1, 1)}              # a path of two edges: m=2 needed; D = [y,z] avoids corner 10
    c = Circuit()
    bad = c.g(ANDN, ('z', 0), ('y', 1))      # corner (1,0) lies in [y,z]  <=>  z0 = 1 and y1 = 0
    out = c.g(NOTU, bad, bad)
    print(f"n=2 m=2 R=path 00-01-11 gates={len(c.gates)}", direct(R, 2, 2, c.gates, out, enc="merge"), flush=True)
    print(f"{time.time() - t0:.0f}s")


def mode_euler():
    from R10_r10_cdrive import c_count
    full2 = set(it.product((0, 1), repeat=2))
    cases = [("n=1 m=3 R={0}", {(0,)}, 1, 3, face_circuit({(0,)}, 1), "tt", None),
             ("n=1 m=3 R={1}", {(1,)}, 1, 3, face_circuit({(1,)}, 1), "tt", None),
             ("n=1 m=3 R={0,1}", {(0,), (1,)}, 1, 3, face_circuit({(0,), (1,)}, 1), "tt", None),
             ("n=2 m=2 full square, Theorem 1 circuit, merged gate clauses (target: 4-cycle)", full2, 2, 2,
              theorem1_circuit(full2, 2), "merge", 1)]
    for label, R, n, m, (g, o), enc, maxdim in cases:
        t0 = time.time()
        C, N, lay = build_machine(n, m, g, o, enc=enc)
        S, N2 = split_clauses(C, N)
        L = cnf_for_legality(S)
        cnt = c_count(L, N2, var_order(L, N2, lay['x']))
        Fs, _ = target(R, n, maxdim)
        chi_t = sum((-1) ** bin(fm).count("1") for fm, v in Fs)
        print(f"{label}: vars={N2} cells={sum(cnt)} chi={sum((-1) ** d * c for d, c in enumerate(cnt))} "
              f"target chi={chi_t} ({time.time() - t0:.0f}s)", flush=True)


# ---------------------------------------------------------------- Lemma 1
def mode_split():
    def cx(cls, N):
        return legal_faces(cnf_for_legality(cls), N, list(range(N)))
    for cl, n, name in [([(0, 0), (0, 0), (0, 1), (0, 1)], 1, "(-x or -x or x or x)"),
                        ([(0, 0), (1, 0), (0, 1), (1, 1)], 2, "(-x or -y or x or y)")]:
        new, N2 = split_clauses([cl], n, normalize_first=False)
        print(f"Lemma 1 without distinct variables: {name} -> {new}: old Betti {betti(cx([cl], n), True, n)[:2]}, "
              f"new Betti {betti(cx(new, N2), True, N2)[:2]}")
    rnd = random.Random(8)
    bad = tested = 0
    for _ in range(3000):
        n = 5
        cls = [[(rnd.randrange(n), rnd.randint(0, 1)) for _ in range(rnd.choice((4, 5, 6)))]
               for _ in range(rnd.randint(1, 3))]
        new, N2 = split_clauses(cls, n, normalize_first=True)
        if N2 > 9:
            continue
        tested += 1
        if betti(cx(cls, n), True, n)[:2] != betti(cx(new, N2), True, N2)[:2]:
            bad += 1
    print(f"normalised first, random clause sets with repeated variables on 5 bits: {tested} tested, {bad} mismatches")
    rnd = random.Random(7)
    bad = tested = 0
    for _ in range(3000):
        n = 4
        cls = [[(rnd.randrange(n), rnd.randint(0, 1)) for _ in range(rnd.choice((4, 5)))]
               for _ in range(rnd.randint(1, 3))]
        new, N2 = split_clauses(cls, n, normalize_first=False)
        if N2 > 8:
            continue
        tested += 1
        if betti(cx(cls, n), True, n)[:2] != betti(cx(new, N2), True, N2)[:2]:
            bad += 1
    print(f"raw split (no normalisation), random clause sets on 4 bits: {tested} tested, {bad} mismatches")


def mode_qmk():
    for m in range(1, 6):
        row = []
        for k in range(1, 6):
            Q = [(i, j) for i in range(m) for j in range(k)]
            chains = [(e,) for e in Q]
            allc = list(chains)
            while chains:
                chains = [c + (e,) for c in chains for e in Q if c[-1][0] < e[0] and c[-1][1] <= e[1]]
                allc += chains
            fac = lambda c: [(c[:j] + c[j + 1:], (-1) ** j) for j in range(len(c))] if len(c) > 1 else []
            b = betti_generic(allc, fac, lambda c: len(c) - 1)
            row.append(f"k={k}: {b[0]}/{b[1]}")
        print(f"Q({m},k) Betti over GF(2)/Q:  " + "  ".join(row))


def mode_torus():
    ring = [v for v in it.product((0, 1), repeat=3) if 0 < sum(v) < 3]
    e = ((1, 0, 0), (1, 1, 0))

    def R_C(C, k):
        R = set()
        for w in it.product(ring, repeat=k):
            if all(t in e for t in w) and not C(tuple(int(t == e[1]) for t in w)):
                continue
            R.add(sum(w, ()))
        return R
    for k in (1, 2):
        for name, C in [("tautology", lambda v: True), ("AND", lambda v: all(v)), ("OR", lambda v: any(v))]:
            R = R_C(C, k)
            F = cube_faces_of_set(R, 3 * k)
            cstar = (sum(1 << (3 * i + 1) for i in range(k)), sum(1 << (3 * i) for i in range(k)))
            print(f"k={k} C={name}: |R_C|={len(R)}, Betti of X(R_C) over GF(2)/Q = {betti(F, True, 3 * k)[:2]}, "
                  f"face c* legal: {cstar in set(F)}")


if __name__ == "__main__":
    {"reduced": mode_reduced, "direct": mode_direct, "euler": mode_euler, "split": mode_split,
     "qmk": mode_qmk, "torus": mode_torus}[sys.argv[1]]()
