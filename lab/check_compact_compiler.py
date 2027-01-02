"""Finite checks for research/universal/compact_compiler.md. Needs numpy and scipy. Writes nothing."""
import itertools as it, random
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components


def rank2(rows):
    piv = {}
    for r in rows:
        while r:
            h = r.bit_length()
            if h not in piv:
                piv[h] = r
                break
            r ^= piv[h]
    return len(piv)


def betti(levels, boundary):
    """levels[d] = list of d-cells; boundary(c) = list of its facets."""
    levels = [l for l in levels if l]
    rk = [0]
    for d in range(1, len(levels)):
        ix = {c: i for i, c in enumerate(levels[d - 1])}
        rk.append(rank2([sum(1 << ix[f] for f in boundary(c)) for c in levels[d]]))
    rk.append(0)
    b = [len(levels[d]) - rk[d] - rk[d + 1] for d in range(len(levels))]
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    return b


# faces of a cube: tuples over 0,1,2 (2 = free)
def corners(F):
    return it.product(*[(0, 1) if c == 2 else (c,) for c in F])


def faces(R, n):
    return [F for F in it.product((0, 1, 2), repeat=n) if all(v in R for v in corners(F))]


def cubical_betti(R, n):
    Fs = faces(R, n)
    bd = lambda F: [F[:i] + (b,) + F[i + 1:] for i in range(n) if F[i] == 2 for b in (0, 1)]
    return betti([[F for F in Fs if F.count(2) == d] for d in range(n + 1)], bd)


def inside(F, G):
    return all(g == 2 or f == g for f, g in zip(F, G))


def chain_betti(Fs, m):
    """Order complex of pairs (i,F): i strictly increasing, F weakly increasing."""
    lev = [[((i, F),) for i in range(m) for F in Fs]]
    while lev[-1]:
        lev.append([c + ((i, G),) for c in lev[-1] for i in range(c[-1][0] + 1, m)
                    for G in Fs if inside(c[-1][1], G)])
    return betti(lev, lambda c: [c[:j] + c[j + 1:] for j in range(len(c))])


def legal_mask(clauses, N):
    s = np.arange(1 << N, dtype=np.int64)
    ok = np.ones(1 << N, bool)
    for cl in clauses:
        sat = np.zeros(1 << N, bool)
        for v, val in cl:
            sat |= ((s >> v) & 1) == val
        ok &= sat
    return ok


def components(ok, N):
    s = np.flatnonzero(ok)
    ix = np.full(1 << N, -1)
    ix[s] = np.arange(len(s))
    a, b = [], []
    for v in range(N):
        t = s[((s >> v) & 1) == 0]
        t = t[ok[t | (1 << v)]]
        a.append(ix[t]); b.append(ix[t | (1 << v)])
    a, b = np.concatenate(a), np.concatenate(b)
    g = lambda keep: connected_components(
        coo_matrix((np.ones(keep.sum()), (a[keep], b[keep])), shape=(len(s), len(s))), False)[1]
    return s, a, b, g


def machine(R, n, m, maxdim):
    """Clauses over x, and per copy: active a, and y,y',z,z'. Face test as direct clauses."""
    x = list(range(n)); N = n; cp = []
    for _ in range(m):
        cp.append((N, [[N + 1 + n * k + i for i in range(n)] for k in range(4)]))
        N += 1 + 4 * n
    C = [[(a, 1) for a, _ in cp]]
    for a, (y, y2, z, z2) in cp:
        for i in range(n):
            for p, q in ((y, y2), (z, z2)):
                C += [[(a, 0), (p[i], 0), (q[i], 1)], [(a, 0), (p[i], 1), (q[i], 0)]]
            C += [[(a, 0), (y[i], 0), (z[i], 1)], [(a, 0), (y[i], 0), (x[i], 1)],
                  [(a, 0), (x[i], 0), (z[i], 1)]]
        good = {F for F in faces(R, n) if F.count(2) <= maxdim}
        for F in it.product((0, 1, 2), repeat=n):
            if F not in good:
                C.append([(a, 0)] + [(y[i], 1 - (F[i] == 1)) for i in range(n)]
                         + [(z[i], 1 - (F[i] != 0)) for i in range(n)])
    for (a, (y, _, z, _)), (b, (Y, _, Z, _)) in it.combinations(cp, 2):
        for i in range(n):
            C += [[(a, 0), (b, 0), (Y[i], 0), (y[i], 1)], [(a, 0), (b, 0), (z[i], 0), (Z[i], 1)]]
    return C, N


def check_reading(C, N, R, n):
    """fit, connected fibres, and component bijection for registered bits 0..n-1."""
    ok = legal_mask(C, N)
    s, a, b, g = components(ok, N)
    rd = s & ((1 << n) - 1)
    code = lambda v: sum(c << i for i, c in enumerate(v))
    fit = set(rd.tolist()) == {code(v) for v in R}
    fib = g(rd[a] == rd[b])
    fibres = all(len(set(fib[rd == r].tolist())) == 1 for r in set(rd.tolist()))
    full = g(np.ones(len(a), bool))
    b0 = cubical_betti(R, n)[0]
    return fit, fibres, full.max() + 1 == b0


def euler(ok, N):
    A = ok.reshape((2,) * N).astype(np.int8)
    for ax in range(N):
        lo, hi = np.take(A, [0], ax), np.take(A, [1], ax)
        A = np.concatenate([lo, hi, lo & hi], ax)
    sgn = A.astype(np.int64)
    for _ in range(N):
        sgn = sgn[0] + sgn[1] - sgn[2]
    return int(sgn)


def subsets(n):
    V = list(it.product((0, 1), repeat=n))
    for k in range(1, 1 << len(V)):
        yield {v for i, v in enumerate(V) if k >> i & 1}


def main():
    # 1. chain lemma: enough copies give the exact Betti numbers, all legal sets n<=3
    for n in (1, 2, 3):
        c = 0
        for R in subsets(n):
            Fs = faces(R, n); m = max(F.count(2) for F in Fs) + 1
            assert chain_betti(Fs, m) == cubical_betti(R, n), R
            c += 1
        print(f"1. n={n}: {c} legal sets, chain complex Betti numbers match")
    full = {v for v in it.product((0, 1), repeat=2)}
    print("   control, full square:", cubical_betti(full, 2), "three copies", chain_betti(faces(full, 2), 3),
          "two copies", chain_betti(faces(full, 2), 2))
    assert chain_betti(faces(full, 2), 2) != cubical_betti(full, 2)

    # 2. whole bit machine
    for R in subsets(1):
        C, N = machine(R, 1, 2, 1); ok = legal_mask(C, N)
        assert all(check_reading(C, N, R, 1))
        assert euler(ok, N) == len(faces({*R}, 1)) - 2 * sum(F.count(2) for F in faces(R, 1))
    print("2. n=1, two copies: 3 legal sets, fit, fibres, components, Euler characteristic")
    c = 0
    for R in subsets(2):
        C, N = machine(R, 2, 2, 1)
        assert all(check_reading(C, N, R, 2)), R
        c += 1
    print(f"   n=2, two copies, edges certified: {c} legal sets, {1<<N} bit states each, all pass")

    # 3. clause splitting preserves Betti numbers
    rnd = random.Random(1); c = 0
    while c < 200:
        n = 5
        cls = [[(v, rnd.randint(0, 1)) for v in rnd.sample(range(n), rnd.choice((4, 5)))]
               for _ in range(rnd.randint(1, 3))]
        M, out = n, []
        for cl in cls:
            cl = cl[:]
            while len(cl) > 3:
                out.append(cl[:2] + [(M, 1)]); cl = [(M, 0)] + cl[2:]; M += 1
            out.append(cl)
        if M > 8:
            continue
        S = lambda C, N: {tuple(int(s) >> i & 1 for i in range(N)) for s in np.flatnonzero(legal_mask(C, N))}
        assert cubical_betti(S(cls, n), n) == cubical_betti(S(out, M), M)
        c += 1
    print(f"3. splitting to width three: {c} random clause sets on 5 bits, Betti numbers match")

    # 4. control: ordinary gate bits, x0 OR x1 with a stored XOR gate
    C = [[(0, 1), (1, 1)]] + [[(0, 1 - p), (1, 1 - q), (2, p ^ q)] for p in (0, 1) for q in (0, 1)]
    r = check_reading(C, 3, {(0, 1), (1, 0), (1, 1)}, 2)
    print("4. control, ordinary gate bit: fit, fibres, components =", tuple(map(bool, r)))
    assert r[0] and not r[2]
    print("ALL CHECKS PASSED")


main()
