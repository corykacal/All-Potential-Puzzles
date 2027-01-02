"""Checks for research/universal/few_bodies.md.

Run: python3 -B lab/few_bodies.py        (pure Python, exact integers, a few seconds)

What it checks.
1. The rule families of the note on small sizes: their cubical complexes X(R) (all grid
   faces whose corners are legal) and the Betti numbers of X(R) over GF(2).
   - pairs(p):  switch 2i equals switch 2i+1 for every i. Expect 2^p points.
   - parity(n): an even number of switches are on. Expect 2^(n-1) points.
   - one_off(p): at most one pair has unequal switches. Expect a connected complex
     of dimension two with b1 = (p-2) 2^(p-1) + 1 and b2 = 0.
   - nae(k): in every block of three switches not all are equal. Expect the torus
     of dimension k: b_i = C(k, i).
2. NAND circuits of the stated sizes for pairs(p) (7p gates, the layout of
   proofs/FewBodies.lean) and for one_off(p), checked on every input.
3. The arithmetic of the cell bound: the Basu-Pollack-Roy sum against (2^17 N^2)^(6m),
   and the resulting least number of tetrahedra for m bodies.
4. The chamber machine of the upper bound: its number of tetrahedra, and for small
   sizes a lattice search over translations confirming that a unit cube in the room
   has exactly one component of poses for each cell.
"""

import itertools
import math
import sys
from collections import deque


# ---------------------------------------------------------------- 1. complexes

def faces_of(n, legal):
    """All faces of the n-cube whose corners are all legal.
    A face is (fixed, free): fixed is a tuple of 0/1/None, free positions are None."""
    faces = {}
    for pattern in itertools.product((0, 1, None), repeat=n):
        free = [i for i in range(n) if pattern[i] is None]
        ok = True
        for bits in itertools.product((0, 1), repeat=len(free)):
            x = list(pattern)
            for i, b in zip(free, bits):
                x[i] = b
            if not legal(tuple(x)):
                ok = False
                break
        if ok:
            faces.setdefault(len(free), []).append(pattern)
    return faces


def gf2_rank(rows):
    """Rank over GF(2) of a list of int bitsets."""
    rank = 0
    pivots = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h in pivots:
                r ^= pivots[h]
            else:
                pivots[h] = r
                rank += 1
                break
    return rank


def betti(n, legal):
    faces = faces_of(n, legal)
    top = max(faces) if faces else -1
    index = {d: {f: i for i, f in enumerate(faces.get(d, []))} for d in range(top + 1)}
    ranks = {}
    for d in range(1, top + 1):
        rows = []
        for f in faces[d]:
            r = 0
            for i in range(n):
                if f[i] is None:
                    for b in (0, 1):
                        g = list(f)
                        g[i] = b
                        r ^= 1 << index[d - 1][tuple(g)]
            rows.append(r)
        ranks[d] = gf2_rank(rows)
    out = []
    for d in range(top + 1):
        c = len(faces[d])
        out.append(c - ranks.get(d, 0) - ranks.get(d + 1, 0))
    return out, {d: len(faces[d]) for d in faces}


def pairs(p):
    return lambda x: all(x[2 * i] == x[2 * i + 1] for i in range(p))


def parity(n):
    return lambda x: sum(x) % 2 == 0


def one_off(p):
    return lambda x: sum(x[2 * i] != x[2 * i + 1] for i in range(p)) <= 1


def nae(k):
    return lambda x: all(len(set(x[3 * i:3 * i + 3])) > 1 for i in range(k))


def check_complexes():
    print("1. Betti numbers of X(R) over GF(2)")
    for p in range(1, 5):
        b, _ = betti(2 * p, pairs(p))
        assert b == [2 ** p], (p, b)
        print(f"   pairs({p}):  n={2*p:2d}  betti={b}  expected [2^{p}]")
    for n in range(2, 8):
        b, _ = betti(n, parity(n))
        assert b == [2 ** (n - 1)], (n, b)
        print(f"   parity({n}): betti={b}  expected [2^{n-1}]")
    for p in range(2, 6):
        b, counts = betti(2 * p, one_off(p))
        b1 = (p - 2) * 2 ** (p - 1) + 1
        while len(b) < 3:
            b.append(0)
        assert b[0] == 1 and b[1] == b1 and b[2] == 0 and len(b) == 3, (p, b)
        print(f"   one_off({p}): n={2*p:2d} faces={counts} betti={b}  expected [1, {b1}, 0]")
    for k in range(1, 4):
        b, _ = betti(3 * k, nae(k))
        assert b == [math.comb(k, i) for i in range(k + 1)], (k, b)
        print(f"   nae({k}):  n={3*k}  betti={b}  (torus of dimension {k})")


# ---------------------------------------------------------------- 2. circuits

def pair_circuit(p):
    """The 7p NAND gates of proofs/FewBodies.lean. A wire is ('x', i) or ('g', k).
    Gate 7i+o for pair i: o=0 not a, o=1 not b, o=2 nand(a,b), o=3 a or b, o=4 a==b,
    o=5 nand(previous good, a==b) (for i=0: nand(g4, g4)), o=6 good so far."""
    gates = []
    for i in range(p):
        a, b = ("x", 2 * i), ("x", 2 * i + 1)
        k = 7 * i
        prev = ("g", k + 4) if i == 0 else ("g", k - 1)
        gates += [(a, a), (b, b), (a, b), (("g", k), ("g", k + 1)),
                  (("g", k + 2), ("g", k + 3)), (prev, ("g", k + 4)),
                  (("g", k + 5), ("g", k + 5))]
    return gates, ("g", 7 * p - 1)


def one_off_circuit(p):
    """NAND gates for 'at most one pair unequal'. Keeps nany = no unequal pair so far and
    ntwo = not two unequal pairs so far."""
    gates = []

    def add(u, v):
        gates.append((u, v))
        return ("g", len(gates) - 1)

    nany = ntwo = None
    for i in range(p):
        a, b = ("x", 2 * i), ("x", 2 * i + 1)
        t = add(a, b)
        u = add(a, t)
        v = add(b, t)
        w = add(u, v)              # a xor b
        nw = add(w, w)             # a == b
        if i == 0:
            nany = nw
            continue
        any_ = add(nany, nany)     # some unequal pair before
        c = add(any_, w)           # not (some before and this one)
        if ntwo is None:
            ntwo = c
        else:
            d = add(ntwo, c)
            ntwo = add(d, d)
        e = add(nany, nw)
        nany = add(e, e)
    out = ntwo if ntwo is not None else add(nany, add(nany, nany))  # p = 1: always true
    return gates, out


def run(gates, out, x):
    val = []
    for u, v in gates:
        s = [x[w[1]] if w[0] == "x" else val[w[1]] for w in (u, v)]
        val.append(not (s[0] and s[1]))
    return x[out[1]] if out[0] == "x" else val[out[1]]


def check_circuits():
    print("2. NAND circuits")
    for p in range(1, 7):
        gates, out = pair_circuit(p)
        assert len(gates) == 7 * p
        for x in itertools.product((False, True), repeat=2 * p):
            assert run(gates, out, x) == pairs(p)(x)
        n, g = 2 * p, len(gates)
        print(f"   pairs({p}): {g} gates = 7p, right on all {2**n} inputs; "
              f"box parts 37n+40g+19 = {37*n+40*g+19} = 354p+19")
    for p in range(1, 7):
        gates, out = one_off_circuit(p)
        for x in itertools.product((False, True), repeat=2 * p):
            assert run(gates, out, x) == one_off(p)(x)
        print(f"   one_off({p}): {len(gates)} gates, right on all {2**(2*p)} inputs")
    sizes = [len(one_off_circuit(p)[0]) for p in range(3, 9)]
    diffs = {sizes[i + 1] - sizes[i] for i in range(len(sizes) - 1)}
    print(f"   one_off gates grow by {diffs} per pair (linear)")


# ---------------------------------------------------------------- 3. arithmetic

POLYS_PER_PAIR = 8 * 16 + 36 * 17   # face normals: 16 corner tests; edge pairs: 16 + one nonzero test


def bpr(s, kp, k, d):
    """Basu-Pollack-Roy (2005, Theorem 1.1, i = 0): sum over j <= k' of C(s,j) 4^j d (2d-1)^(k-1)."""
    return sum(math.comb(s, j) * 4 ** j for j in range(kp + 1)) * d * (2 * d - 1) ** (k - 1)


def check_arithmetic():
    print("3. Cell bound arithmetic")
    assert POLYS_PER_PAIR == 740
    for m in (1, 2, 4):
        for N in (m + 1, 10, 100, 1000):
            s = POLYS_PER_PAIR * (N * N // 2)
            exact = bpr(s, 6 * m, 12 * m, 4)
            simple = (2 ** 17 * N * N) ** (6 * m)
            assert exact <= simple
            print(f"   m={m} N={N:5d}: log2 BPR = {math.log2(exact):9.1f} <= log2 (2^17 N^2)^(6m) = {math.log2(simple):9.1f}")
    print("   least log2 N forced for pairs(p), n = 2p switches: log2 N >= p/(12m) - 17/2")
    for n in (100, 1000, 10000):
        p = n // 2
        row = []
        for m in (1, 4, 10):
            row.append(f"m={m}: {p/(12*m) - 8.5:8.1f}")
        print(f"   n={n:6d}  " + "  ".join(row))
    print("   least m for N <= n^c (c = 3): m >= p / (6 (17 + 2 c log2 n))")
    for n in (100, 1000, 10000, 100000):
        p = n // 2
        c = 3
        r = math.ceil(c * math.log2(n))
        mmin = p / (6 * (17 + 2 * r))
        print(f"   n={n:6d}: m >= {mmin:8.2f}   (n / log2 n = {n/math.log2(n):8.1f})")
    print("   markers: a free rule on n switches read by n marker planes needs 2^n <= (25(4n+1))^(6m)")
    for n in (50, 100, 1000):
        m = 1
        while 2 ** n > (25 * (4 * n + 1)) ** (6 * m):
            m += 1
        print(f"   n={n:5d}: at least {m} bodies")


# ---------------------------------------------------------------- 4. chamber machine

def chamber_counts(p, m):
    """Tetrahedra of the chamber machine for pairs(p) with m bodies (the note, Theorem 3)."""
    js = [p // m + (1 if i < p % m else 0) for i in range(m)]
    total = 0
    for j in js:
        a = [j // 3 + (1 if t < j % 3 else 0) for t in range(3)]
        walls = sum(2 ** t + 1 for t in a)       # slabs across each axis, outer ones included
        total += 5 * walls + 5                   # five tetrahedra per slab, five for the cube
        assert 2 ** sum(a) == 2 ** j
    return total, js


def lattice_components(a):
    """Room of 2^a[0] x 2^a[1] x 2^a[2] cells of side 3 with walls of thickness 1 (unit
    lattice). A unit cube translates by steps of 1/2 (doubled lattice). Count components
    of its translational free space."""
    dims = [4 * (2 ** t) + 1 for t in a]          # outer size in units
    solid = set()
    for axis in range(3):
        for w in range(2 ** a[axis] + 1):
            c = 4 * w                           # wall occupies [c, c+1] along axis
            for u in range(dims[(axis + 1) % 3]):
                for v in range(dims[(axis + 2) % 3]):
                    q = [0, 0, 0]
                    q[axis] = c
                    q[(axis + 1) % 3] = u
                    q[(axis + 2) % 3] = v
                    solid.add(tuple(q))
    # cube at doubled position P occupies [P/2, P/2+1]^3; it overlaps unit cell q in interior
    # when q < P/2 + 1 and q + 1 > P/2 on every axis.

    def free(P):
        lo = [P[i] / 2 for i in range(3)]
        for i in range(3):
            if lo[i] < 0 or lo[i] + 1 > dims[i]:
                return False
        rng = [range(math.floor(lo[i] - 1) + 1, math.ceil(lo[i] + 1)) for i in range(3)]
        for q in itertools.product(*rng):
            if q in solid and all(q[i] < lo[i] + 1 and q[i] + 1 > lo[i] for i in range(3)):
                return False
        return True

    pts = [P for P in itertools.product(*[range(2 * d) for d in dims]) if free(P)]
    S = set(pts)
    seen = set()
    comps = 0
    for P in pts:
        if P in seen:
            continue
        comps += 1
        dq = deque([P])
        seen.add(P)
        while dq:
            X = dq.popleft()
            for i in range(3):
                for s in (-1, 1):
                    Y = list(X)
                    Y[i] += s
                    Y = tuple(Y)
                    if Y in S and Y not in seen:
                        seen.add(Y)
                        dq.append(Y)
    return comps


def check_chambers():
    print("4. Chamber machine")
    for a in ((0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 0)):
        c = lattice_components(a)
        assert c == 2 ** sum(a), (a, c)
        print(f"   room {[2**t for t in a]} cells: {c} components of translations (expected {2**sum(a)})")
    for n, m in ((100, 4), (100, 10), (1000, 40), (1000, 100)):
        p = n // 2
        N, js = chamber_counts(p, m)
        lower = p / (12 * m) - 8.5
        print(f"   n={n:5d} m={m:4d}: N = {N:12d} tetrahedra, log2 N = {math.log2(N):6.1f};"
              f" lower bound log2 N >= {lower:6.1f}; upper p/(3m)+log2 m+6 = {p/(3*m)+math.log2(m)+6:6.1f}")
        assert math.log2(N) <= p / (3 * m) + math.log2(m) + 6


if __name__ == "__main__":
    check_complexes()
    check_circuits()
    check_arithmetic()
    check_chambers()
    print("all checks passed")
    sys.exit(0)
