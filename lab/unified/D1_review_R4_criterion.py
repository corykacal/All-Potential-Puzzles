"""Referee R4. Independent implementation of criterion (*) of D1/NOTE.md, Theorem 2.

A complex is a list of facets (frozensets of hashable vertices). star(K) returns (verdict, reason).
pi_1(|L| minus |L^(l-3)|) is read off the dual 2-complex: one node per facet, one edge per ridge with two
facets, one 2-cell per codimension-two face whose link is a circle (none when its link is an arc).
Finiteness: Tietze reduction, then free rank of the abelianization (positive => infinite), then Todd-Coxeter
(closes => finite), then low index subgroups with infinite abelianization (=> infinite). Otherwise "unknown".
No repo code is imported here.
"""
from itertools import combinations, permutations, product
from collections import defaultdict, deque

# ---------------------------------------------------------------- basic complexes
def fs(x): return frozenset(x)
def cx(facets):
    F = {fs(f) for f in facets}
    if len({len(f) for f in F}) <= 1: return list(F)
    return [f for f in F if not any(f < g for g in F)]
def dim(F): return max(map(len, F)) - 1
def faces(F, size): return {fs(c) for f in F for c in combinations(sorted(f), size)}
def link(F, s): return cx([f - s for f in F if s < f])
def connected(F):
    F = [f for f in F if f]
    if not F: return False
    adj = defaultdict(list)
    for i, f in enumerate(F):
        for v in f: adj[v].append(i)
    seen, todo = {0}, [0]
    while todo:
        for v in F[todo.pop()]:
            for j in adj[v]:
                if j not in seen: seen.add(j); todo.append(j)
    return len(seen) == len(F)

# ---------------------------------------------------------------- the regular group of a link
def regular_group(L):
    """Presentation of pi_1(|L| \\ |L^(l-3)|), L pure of dimension l>=1, ridges in <=2 facets and
    codimension-two links connected (checked). Returns (connected?, number of generators, relators)."""
    l = dim(L); facets = list(L); idx = {f: i for i, f in enumerate(facets)}
    assert all(len(f) == l + 1 for f in facets)
    ridge = defaultdict(list)
    for f in facets:
        for v in f: ridge[f - {v}].append(idx[f])
    assert max(map(len, ridge.values())) <= 2
    inner = {r: tuple(p) for r, p in ridge.items() if len(p) == 2}
    adj = defaultdict(list)
    for r, (a, b) in inner.items(): adj[a].append((b, r)); adj[b].append((a, r))
    tree, seen, todo = set(), {0}, deque([0])
    while todo:
        a = todo.popleft()
        for b, r in adj[a]:
            if b not in seen: seen.add(b); tree.add(r); todo.append(b)
    conn = len(seen) == len(facets)
    gen = {}
    for r in inner:
        if r not in tree: gen[r] = len(gen) + 1
    def letter(r, a):                       # crossing ridge r starting in facet a
        if r in tree: return 0
        return gen[r] if inner[r][0] == a else -gen[r]
    rel = []
    if l >= 2:
        cod2 = defaultdict(list)
        for f in facets:
            for c in combinations(sorted(f), 2): cod2[f - fs(c)].append((idx[f], c))
        for s, inc in cod2.items():
            nb = defaultdict(list)          # vertices u of the circle/arc link, edges = facets
            for i, (u, v) in inc: nb[u].append((v, i)); nb[v].append((u, i))
            if any(len(x) == 1 for x in nb.values()): continue      # arc: no 2-cell
            u0 = next(iter(nb)); u, i = nb[u0][0]; word = []; n = 1
            while True:                     # standing in facet i, leave it through the ridge s+u
                j = [(v, k) for v, k in nb[u] if k != i]
                assert len(j) == 1
                v, k = j[0]; word.append(letter(s | {u}, i)); u, i = v, k; n += 1
                if i == nb[u0][0][1]: break
            assert n - 1 == len(inc)        # the circle uses every incident facet: link connected
            rel.append([x for x in word if x])
    return conn, len(gen), rel

# ---------------------------------------------------------------- finitely presented groups
def freduce(w):
    out = []
    for x in w:
        if out and out[-1] == -x: out.pop()
        else: out.append(x)
    while len(out) > 1 and out[0] == -out[-1]: out = out[1:-1]
    return out
def tietze(n, rel):
    """Eliminate generators that occur exactly once in some relator, shortest first."""
    gens = set(range(1, n + 1)); R = {tuple(r) for r in (freduce(r) for r in rel) if r}
    occ = defaultdict(set)
    for r in R:
        for x in r: occ[abs(x)].add(r)
    import heapq
    heap = [(len(r), r) for r in R]; heapq.heapify(heap)
    while heap:
        ln, r = heapq.heappop(heap)
        if r not in R: continue
        cnt = defaultdict(int)
        for x in r: cnt[abs(x)] += 1
        cand = [g for g in cnt if cnt[g] == 1]
        if not cand: continue
        g = min(cand, key=lambda g: sum(map(len, occ[g])))
        if ln > 3 and sum(len(s) for s in occ[g]) * ln > 20000: continue
        i = next(i for i, x in enumerate(r) if abs(x) == g)
        rest = list(r[i+1:] + r[:i]); val = [-x for x in reversed(rest)]
        if r[i] < 0: val = [-x for x in reversed(val)]
        inv = [-x for x in reversed(val)]
        R.discard(r)
        for x in r: occ[abs(x)].discard(r)
        for s in list(occ[g]):
            R.discard(s)
            for x in s: occ[abs(x)].discard(s)
            t = []
            for x in s: t += val if x == g else inv if x == -g else [x]
            t = tuple(freduce(t))
            if t and t not in R:
                R.add(t); heapq.heappush(heap, (len(t), t))
                for x in t: occ[abs(x)].add(t)
        gens.discard(g)
    # canonical up to rotation/inversion, renumber
    num = {g: i + 1 for i, g in enumerate(sorted(gens))}
    out = set()
    for r in R:
        r = [num[abs(x)] * (1 if x > 0 else -1) for x in r]
        best = min(tuple(q[i:] + q[:i]) for q in (r, [-x for x in reversed(r)]) for i in range(len(r)))
        out.add(best)
    return len(gens), [list(r) for r in sorted(out, key=lambda r: (len(r), r))]
def snf_invariants(rows, n):
    """(free rank, torsion list) of Z^n / row span, by integer elimination."""
    A = [r[:] for r in rows if any(r)]; tors = []; cols = n
    while A:
        i, j = min(((i, j) for i, r in enumerate(A) for j, x in enumerate(r) if x), key=lambda p: abs(A[p[0]][p[1]]))
        while True:
            p = A[i][j]; done = True
            for k in range(len(A)):
                if k != i and A[k][j]:
                    q = A[k][j] // p; A[k] = [a - q*b for a, b in zip(A[k], A[i])]
                    if A[k][j]: done = False
            if not done:
                i = min((k for k in range(len(A)) if A[k][j]), key=lambda k: abs(A[k][j])); continue
            for m in range(len(A[i])):
                if m != j and A[i][m]:
                    q = A[i][m] // p
                    for r in A: r[m] -= q*r[j]
                    if A[i][m]: done = False
            if not done:
                j = min((m for m in range(len(A[i])) if A[i][m]), key=lambda m: abs(A[i][m])); continue
            bad = next(((k, m) for k in range(len(A)) if k != i for m in range(len(A[k])) if A[k][m] % p), None)
            if bad is None: break
            A[i] = [a + b for a, b in zip(A[i], A[bad[0]])]
        if abs(p) != 1: tors.append(abs(p))
        cols -= 1
        A = [[x for m, x in enumerate(r) if m != j] for k, r in enumerate(A) if k != i]
        A = [r for r in A if any(r)]
    return cols, sorted(tors)
def abelian(n, rel):
    rows = []
    for r in rel:
        v = [0]*n
        for x in r: v[abs(x)-1] += 1 if x > 0 else -1
        rows.append(v)
    return snf_invariants(rows, n)
def todd_coxeter(n, rel, limit=20000):
    """HLT coset enumeration over the trivial subgroup. Order, or None if the limit is hit."""
    if n == 0: return 1
    m = 2*n
    col = lambda x: 2*(x-1) if x > 0 else 2*(-x-1)+1
    R = [[col(x) for x in r] for r in rel]
    R += [[2*i, 2*i+1] for i in range(n)]
    T = [[-1]*m]; par = [0]
    def find(a):
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    def merge(a, b):
        q = deque([(a, b)])
        while q:
            a, b = q.popleft(); a, b = find(a), find(b)
            if a == b: continue
            if a > b: a, b = b, a
            par[b] = a
            for x in range(m):
                c = T[b][x]
                if c < 0: continue
                T[b][x] = -1; c = find(c)
                if T[c][x ^ 1] >= 0 and find(T[c][x ^ 1]) == a or T[c][x^1] == b: T[c][x ^ 1] = -1
                if T[a][x] >= 0: q.append((T[a][x], c))
                elif T[c][x ^ 1] >= 0: q.append((T[c][x ^ 1], a)); T[a][x] = c
                else: T[a][x] = c; T[c][x ^ 1] = a
    def step(a, x):
        b = T[a][x]
        return -1 if b < 0 else find(b)
    def define(a, x):
        T.append([-1]*m); b = len(T)-1; par.append(b); T[a][x] = b; T[b][x ^ 1] = a; return b
    a = 0
    while a < len(T):
        if find(a) != a: a += 1; continue
        for r in R:
            if find(a) != a: break
            i, j, f, b = 0, len(r)-1, a, a
            while True:
                while i <= j and step(f, r[i]) >= 0: f = step(f, r[i]); i += 1
                if i > j:
                    if f != b: merge(f, b)
                    break
                while j >= i and step(b, r[j] ^ 1) >= 0: b = step(b, r[j] ^ 1); j -= 1
                if j < i: merge(f, b); break
                if i == j:
                    T[f][r[i]] = b; T[b][r[i] ^ 1] = f; break
                f = define(f, r[i]); i += 1
                if len(T) > limit: return None
        if find(a) == a:
            for x in range(m):
                if T[a][x] < 0: define(a, x)
        a += 1
    live = [a for a in range(len(T)) if find(a) == a]
    for a in live:                          # verify the closed table: permutations and relators
        for x in range(m):
            b = step(a, x); assert b >= 0 and step(b, x ^ 1) == a
        for r in R:
            b = a
            for x in r: b = step(b, x)
            assert b == a
    return len(live)
def actions(n, rel, k):
    """Transitive permutation actions of degree k (all tuples; fine for small n, k)."""
    P = list(permutations(range(k)))
    inv = {p: tuple(sorted(range(k), key=lambda i: p[i])) for p in P}
    if len(P)**n > 300000: return
    for t in product(P, repeat=n):
        ok = True
        for r in rel:
            for i in range(k):
                j = i
                for x in r: j = t[x-1][j] if x > 0 else inv[t[-x-1]][j]
                if j != i: ok = False; break
            if not ok: break
        if not ok: continue
        seen, todo = {0}, [0]
        while todo:
            a = todo.pop()
            for p in t:
                for b in (p[a], inv[p][a]):
                    if b not in seen: seen.add(b); todo.append(b)
        if len(seen) == k: yield t
def cover_abelian(n, rel, t):
    """H_1 of the cover (stabilizer subgroup) belonging to a transitive action, by Reidemeister-Schreier."""
    k = len(t[0]) if n else 1; e = {}
    for g in range(n):
        for i in range(k): e[(g, i)] = len(e)
    inv = [tuple(sorted(range(k), key=lambda i: p[i])) for p in t]
    rows = []
    for r in rel:
        for i in range(k):
            v = [0]*len(e); j = i
            for x in r:
                if x > 0: v[e[(x-1, j)]] += 1; j = t[x-1][j]
                else: j = inv[-x-1][j]; v[e[(-x-1, j)]] -= 1
            rows.append(v)
    seen, todo = {0}, [0]                   # kill a spanning tree
    while todo:
        a = todo.pop()
        for g in range(n):
            for b, key in ((t[g][a], (g, a)), (inv[g][a], (g, inv[g][a]))):
                if b not in seen:
                    seen.add(b); todo.append(b); v = [0]*len(e); v[e[key]] = 1; rows.append(v)
    return snf_invariants(rows, len(e))
def finite(n, rel, limit=20000):
    n, rel = tietze(n, rel)
    if n == 0: return True, "order 1"
    fr, tors = abelian(n, rel)
    if fr: return False, f"abelianization has free rank {fr}"
    o = todd_coxeter(n, rel, limit)
    if o: return True, f"order {o}"
    for k in range(2, 6):
        for t in actions(n, rel, k):
            fr, _ = cover_abelian(n, rel, t)
            if fr: return False, f"index {k} subgroup has free abelian rank {fr}"
    return None, f"unknown: {n} gens, {rel[:6]}"

# ---------------------------------------------------------------- criterion (*)
def star(K, verbose=False):
    K = cx(K); d = dim(K)
    if not connected(K): raise ValueError("connected complexes only")
    if any(len(f) != d + 1 for f in K): return False, "not pure"
    if d == 0: return True, "point"
    rid = defaultdict(int)
    for f in K:
        for v in f: rid[f - {v}] += 1
    if d >= 1 and max(rid.values()) > 2: return False, "ridge in three facets"
    memo = {}; log = []
    for size in range(d - 1, 0, -1):        # faces with `size` vertices, codimension d+1-size >= 2
        c = d + 1 - size
        for s in faces(K, size):
            L = link(K, s)
            if not connected(L): return False, f"disconnected link, codim {c}"
            if c >= 3:
                conn, n, rel = regular_group(L)
                assert conn                 # must follow from connected links in higher dimension
                key = tietze(n, rel); key = (key[0], tuple(map(tuple, key[1])))
                if key not in memo: memo[key] = finite(key[0], [list(r) for r in key[1]])
                ok, why = memo[key]; log.append((c, sorted(s), why))
                if ok is None: return None, f"codim {c}: {why}"
                if not ok: return False, f"codim {c} face {sorted(s)}: {why}"
    if verbose: return True, log
    return True, "all links pass"
