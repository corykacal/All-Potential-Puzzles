"""Independent checks for research/universal/compact_compiler.md, compiled from the text of the note.

1. Clause splitting needs clauses without a literal and its opposite. Smallest failure: one variable, one clause.
2. Hidden bits of Theorem 2 when every wide containment clause is split alone, and when the split bit is shared.
3. Every closed legal face has a preimage that collapses to a point, for one switch, with and without sharing.
4. The chain complex with m copies: every preimage of a closed face collapses to a point for m = dim + 1 and m = dim + 2.
5. A face test built from a circuit for the legal settings in fixed dimension k, and its number of gates.

Plain Python, writes nothing. A complex that collapses to one cell is contractible. A literal is +-(v+1).
"""
import itertools as it
import random
from collections import Counter


# ---------------------------------------------------------------- cubical complexes of clauses
def face_ok(c, F):
    return any((-l in c) if F[abs(l) - 1] == 2 else (F[abs(l) - 1] == (l > 0)) for l in c)


def cells(clauses, N, fixed):
    """All faces (0, 1, 2 = free) whose corners all satisfy the clauses. Variables in `fixed` keep their value."""
    due = [[] for _ in range(N)]
    for c in clauses:
        due[max(abs(l) for l in c) - 1].append(c)
    level = [()]
    for v in range(N):
        vals = (fixed[v],) if v in fixed else (0, 1, 2)
        level = [G for F in level for s in vals for G in (F + (s,),) if all(face_ok(c, G) for c in due[v])]
    return level


def facets(F):
    return [F[:i] + (s,) + F[i + 1:] for i, f in enumerate(F) if f == 2 for s in (0, 1)]


def collapse(S, facets):
    """Remove free faces as long as there are any. Returns what is left. The homotopy type is kept."""
    up = {c: set() for c in S}
    for c in S:
        for f in facets(c):
            up[f].add(c)
    todo = [c for c in S if len(up[c]) == 1]
    while todo:
        c = todo.pop()
        if c not in up or len(up[c]) != 1:
            continue
        t = next(iter(up[c]))
        for d in (t, c):
            for f in facets(d):
                if f in up:
                    up[f].discard(d)
                    if len(up[f]) == 1:
                        todo.append(f)
            del up[d]
    return list(up)


def split(clauses, N):
    out = []
    for c in clauses:
        c = list(c)
        while len(c) > 3:
            N += 1
            out.append([c[0], c[1], N])
            c = [-N] + c[2:]
        out.append(c)
    return out, N


def splitting():
    new, N = split([[1, 1, -1, -1]], 1)
    before, after = cells([[1, 1, -1, -1]], 1, {}), cells(new, N, {})
    assert len(before) == 3 and sorted(after) == [(0, 1), (1, 0)]
    print("1. clause (p or p or not p or not p): before splitting one edge, after splitting the two points", after)
    tally = Counter()
    for n, k in ((1, 4), (1, 5), (2, 4), (2, 5), (3, 4)):
        for c in it.product([s * v for v in range(1, n + 1) for s in (1, -1)], repeat=k):
            new, N = split([c], n)
            good = all(len(collapse(cells(new, N, {v: f for v, f in enumerate(F) if f < 2}), facets)) == 1
                       for F in it.product((0, 1, 2), repeat=n) if face_ok(c, F))
            tally[any(-l in c for l in c), good] += 1
    assert tally[False, False] == 0 and tally[True, False] > 0
    print("   all clauses of length 4 and 5 on one and two variables and of length 4 on three, every closed legal face:")
    print(f"   no opposite pair, repeats allowed: {tally[False, True]} keep the shape, {tally[False, False]} fail")
    print(f"   with an opposite pair: {tally[True, True]} keep the shape, {tally[True, False]} fail")


# ---------------------------------------------------------------- the machine
def machine(n, m, output, share):
    """Machine of Theorem 2 without gates. output: None (every face legal) or (0 for y / 1 for z, place, value)."""
    N, cp, C, late = n, [], [], []
    for _ in range(m):
        cp.append((N + 1, [[N + 2 + n * b + i for i in range(n)] for b in range(4)]))
        N += 1 + 4 * n
    C.append([a for a, _ in cp])
    for a, (y, z, y2, z2) in cp:
        for i in range(n):
            C += [[-a, -y[i], y2[i]], [-a, y[i], -y2[i]], [-a, -z[i], z2[i]], [-a, z[i], -z2[i]],
                  [-a, -y[i], z[i]], [-a, -y[i], i + 1], [-a, -(i + 1), z[i]]]
        if output:
            C.append([-a, (y, z)[output[0]][output[1]] * (1 if output[2] else -1)])
    for i in range(m - 1):
        a, (y, z, _, _) = cp[i]
        for k in range(n):
            for mine, side in ((y[k], 0), (-z[k], 1)):
                other = [(-cp[j][0], -cp[j][1][0][k] if side == 0 else cp[j][1][1][k]) for j in range(i + 1, m)]
                if share:
                    N += 1
                    late.append([-a, mine, N])
                    late += [[-N, b, l] for b, l in other]
                else:
                    late += [[-a, mine, b, l] for b, l in other]
    return split(C + late, N)


def sizes():
    print("2. every face legal (circuit of constant size), m = n + 1. Hidden bits split alone, shared, and m(n+1):")
    for n in (1, 2, 4, 8, 16, 32):
        m = n + 1
        a, s = machine(n, m, None, False)[1] - n, machine(n, m, None, True)[1] - n
        long = max(m - 3, 0)
        assert a == m * (4 * n + 1) + n * m * (m - 1) + long and s == m * (4 * n + 1) + 2 * n * (m - 1) + long
        print(f"   n={n:2d}: {a:6d} {s:5d} {m * (n + 1):5d}   ratio {a / (m * (n + 1)):5.1f} {s / (m * (n + 1)):4.1f}")


def one_switch():
    k = big = 0
    for share in (False, True):
        for R, out in (((0, 1), None), ((1,), (0, 0, 1)), ((0,), (1, 0, 0))):
            C, N = machine(1, 2, out, share)
            for r in (0, 1, 2):
                S = cells(C, N, {0: r} if r < 2 else {})
                legal = r in R or (r == 2 and len(R) == 2)
                if legal:
                    assert len(collapse(S, facets)) == 1
                elif r < 2:
                    assert not S
                k += 1
                big = max(big, len(S))
    print(f"3. one switch, two copies, split 3-CNF: {k} preimages, at most {big} faces, points or empty as they should be")


# ---------------------------------------------------------------- chains of faces with copy numbers
def inside(F, G):
    return all(g == 2 or f == g for f, g in zip(F, G))


def legal_faces(R, n):
    corners = lambda F: it.product(*[(0, 1) if f == 2 else (f,) for f in F])
    return [F for F in it.product((0, 1, 2), repeat=n) if all(v in R for v in corners(F))]


def joined():
    """Cells (active bits, chain, x) of the machine with each inactive copy shrunk to one state."""
    def build(P, m, sigma):
        below = [F for F in it.product((0, 1, 2), repeat=len(sigma)) if inside(F, sigma)]
        level, out = [(None,) * i + ((s, F),) for i in range(m) for F in P for s in (1, 2)], []
        while level:
            nxt = []
            for c in level:
                F0 = next(x for x in c if x)[1]
                if any(x and x[0] == 1 for x in c):
                    d = c + (None,) * (m - len(c))
                    out += [(d, x) for x in below if inside(x, F0)]
                last = c[-1][1]
                nxt += [c + (None,) * g + ((s, G),) for g in range(m - len(c)) for G in P if inside(last, G)
                        for s in (1, 2)]
            level = nxt
        return out

    def fac(c):
        a, x = c
        out = [(a, y) for y in facets(x)]
        for i, s in enumerate(a):
            if s and s[0] == 2:
                out += [(a[:i] + (t,) + a[i + 1:], x) for t in (None, (1, s[1]))]
        return out
    return build, fac


def copies():
    build, fac = joined()
    seen = fail = 0
    for n in (1, 2, 3):
        V = list(it.product((0, 1), repeat=n))
        sets = [{v for i, v in enumerate(V) if k >> i & 1} for k in range(1, 1 << len(V))]
        if n == 3:
            sets = random.Random(3).sample(sets, 24)
        for R in sets:
            P = legal_faces(R, n)
            d = max(F.count(2) for F in P)
            for m in ((d + 1, d + 2) if n < 3 else (d + 1,)):
                for sigma in P:
                    assert len(collapse(build(P, m, sigma), fac)) == 1, (R, m, sigma)
                    seen += 1
            if d and n < 3:
                fail += any(len(collapse(build(P, d, s), fac)) != 1 for s in P)
                assert any(len(collapse(build(P, d, s), fac)) != 1 for s in P)
    print(f"4. copies with switches, all legal sets for n = 1, 2 and 24 for n = 3: {seen} preimages collapse to a point")
    print(f"   control with m = dim: all {fail} legal sets of positive dimension for n = 1, 2 leave a preimage that does not")


# ---------------------------------------------------------------- a face test from a circuit for settings
def face_test(n, k, gates, out):
    """Circuit for 'at most k places differ and all 2^k corners pass'. Wires 0..n-1 are y, n..2n-1 are z."""
    G = []

    def g(f, *w):
        G.append((f, w))
        return 2 * n + len(G) - 1
    AND, OR, NOT = (lambda a, b: a & b), (lambda a, b: a | b), (lambda a: 1 - a)
    used = sorted({w for _, ws in gates for w in ws if w < n} | ({out} if out < n else set()))
    zero = g(lambda: 0)
    count = [g(lambda: 1)] + [zero] * k                # count[r] = exactly r free places so far
    slot = {}
    bad = zero
    for t in range(n):
        free = g(lambda a, b: a ^ b, t, n + t)
        fixed = g(NOT, free)
        hit = [g(AND, free, count[r]) for r in range(k + 1)]
        slot[t] = hit[:k]                               # place t is free place number r
        bad = g(OR, bad, hit[k])
        count = [g(OR, g(AND, fixed, count[r]), hit[r - 1]) if r else g(AND, fixed, count[0]) for r in range(k + 1)]
    ok = g(NOT, bad)
    high = {(t, 0): t for t in used}                    # value of place t at corner S, built up one free place at a time
    for S in range(1, 1 << k):
        r = S.bit_length() - 1
        for t in used:
            high[t, S] = g(OR, high[t, S ^ (1 << r)], slot[t][r])
    for S in range(1 << k):
        wire = [high.get((t, S)) for t in range(n)]
        for f, ws in gates:
            wire.append(g(f, *[wire[w] for w in ws]))
        ok = g(AND, ok, wire[out])
    return G, ok


def fixed_dimension():
    rnd = random.Random(5)
    fs = [lambda a, b: a & b, lambda a, b: a | b, lambda a, b: a ^ b, lambda a, b: 1 - (a & b)]
    done = Counter()
    worst = 0
    for _ in range(500):
        n, s = rnd.randint(1, 4), rnd.randint(0, 7)
        gates = [(rnd.choice(fs), (rnd.randrange(n + j), rnd.randrange(n + j))) for j in range(s)]
        out = rnd.randrange(n + s)
        R = set()
        for v in it.product((0, 1), repeat=n):
            w = list(v)
            for f, ws in gates:
                w.append(f(*[w[i] for i in ws]))
            if w[out]:
                R.add(v)
        P = set(legal_faces(R, n))
        k = max([F.count(2) for F in P], default=0)
        G, o = face_test(n, k, gates, out)
        for F in it.product((0, 1, 2), repeat=n):
            w = [int(f == 1) for f in F] + [int(f > 0) for f in F]
            for f, ws in G:
                w.append(f(*[w[i] for i in ws]))
            assert w[o] == (F in P)
        done[k] += 1
        worst = max(worst, len(G) / (2 ** k * (s + 1) + n * (k + 1)))
    print(f"5. face tests from {sum(done.values())} random circuits, by dimension {dict(sorted(done.items()))}, all faces right;"
          f" gates at most {worst:.1f} (2^k (|C|+1) + n(k+1))")


splitting()
sizes()
one_switch()
copies()
fixed_dimension()
print("ALL CHECKS PASSED")
