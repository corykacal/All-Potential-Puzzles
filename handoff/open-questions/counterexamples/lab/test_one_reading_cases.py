"""Independent finite checks for one_reading_ratio, two_readings, directed_price and minimum_travel.
Usage: python3 -B lab/test_one_reading_cases.py          about half a minute
       python3 -B lab/test_one_reading_cases.py trees 10  only the tree search, for n up to 10 (minutes; needs scipy)
Everything is exact integer or Fraction arithmetic, except the linear programs over trees."""
import itertools, random, sys
from collections import defaultdict, deque
from fractions import Fraction as Q
C = itertools.combinations
def cyc(n, i, j): return min((i-j) % n, (j-i) % n)
def best(n): return min(Q(n//2), Q(n+3, 3))

# 1. Least factor of the n-cycle over tree metrics. Leaves are hung one by one on any edge; an edge is the set of leaves beyond it.
def hang(tree, x):
    for k, s in enumerate(tree):
        yield [t | {x} if s < t else t for m, t in enumerate(tree) if m != k] + [s, s | {x}, frozenset({x})]
def is_planar(tree):
    L = sorted(set().union(*tree) | {0})
    return all(sum((L[a] in s) != (L[a-1] in s) for a in range(len(L))) == 2 for s in tree)
def factor(n, tree, leaves):
    """least R with cyc <= tree distance <= R*cyc on the given leaves, over all edge lengths >= 0"""
    from scipy.optimize import linprog
    A = []; b = []
    for i, j in C(leaves, 2):
        row = [float((i in s) != (j in s)) for s in tree]; c = cyc(n, i, j)
        A += [[-x for x in row]+[0.], row+[-float(c)]]; b += [-c, 0.]
    return linprog([0.]*len(tree)+[1.], A_ub=A, b_ub=b, bounds=[(0, None)]*(len(tree)+1), method='highs').fun
def search(n, planar):
    """A partial tree is dropped only if its factor is already at least the best complete tree. The first bound is the formula plus
    1/1000, so a result equal to the formula means that the formula is attained and that no tree is better (up to 1e-7)."""
    order = [0]
    while len(order) < n:
        order.append(max((x for x in range(n) if x not in order), key=lambda x: (min(cyc(n, x, y) for y in order), sum(cyc(n, x, y) for y in order))))
    top = [float(best(n))+1e-3]; found = [None]; count = [0]
    def rec(tree, k):
        kids = []
        for t in hang(tree, order[k]):
            if planar and not is_planar(t): continue
            v = factor(n, t, order[:k+1]); count[0] += 1; kids.append((v, len(kids), t))
        for v, _, t in sorted(kids):
            if v < top[0]-1e-7:
                if k+1 == n: top[0] = found[0] = v
                else: rec(t, k+1)
    rec([frozenset({order[1]})], 2); return found[0], count[0]
def trees(N, P):
    try: import scipy
    except ImportError: print("1. skipped, scipy is missing"); return
    for planar, top in ((False, N), (True, P)):
        out = []
        for n in range(4, top+1):
            v, c = search(n, planar); assert v is not None and abs(v-float(best(n))) < 1e-6; out.append(f"{n}:{best(n)} ({c} programs)")
        print("1. least factor over", "trees in cyclic order," if planar else "all trees,", "  ".join(out), flush=True)

# 2. Travel of one reading on a triangulated surface. A node is a triangle at an integer level; its level set there is connected.
def travel(tris, f, seats):
    up = {}
    def find(x):
        while up.setdefault(x, x) != x: up[x] = up[up[x]]; x = up[x]
        return x
    for k, t in enumerate(tris):
        for a in t: up[find((k, f[a]))] = find(('v', a))
        for a, b in C(sorted(t), 2):
            for l in range(min(f[a], f[b]), max(f[a], f[b])+1): up[find((k, l))] = find(('e', a, b, l))
    adj = defaultdict(set)
    for k, t in enumerate(tris):
        lo, hi = min(f[a] for a in t), max(f[a] for a in t)
        for l in range(lo, hi):
            a, b = find((k, l)), find((k, l+1)); adj[a].add(b); adj[b].add(a)
    D = {}
    for s in seats:
        r = find(('v', s)); d = {r: 0}; q = deque([r])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y not in d: d[y] = d[x]+1; q.append(y)
        for t in seats: D[s, t] = d[find(('v', t))]
    return D
def ratio(D, n):
    low = min(Q(D[i, j], cyc(n, i, j)) for i, j in C(range(n), 2))
    return max(D[i, (i+1) % n] for i in range(n))/low if low else None
def four(D, P): return all((lambda s: s[1] == s[2])(sorted((D[a, b]+D[c, d], D[a, c]+D[b, d], D[a, d]+D[b, c]))) for a, b, c, d in C(P, 4))
def discs():
    cone = lambda n: [('o', ('r', k), ('r', (k+1) % (2*n))) for k in range(2*n)]
    def run(n, h):                                        # rim corners at even places, middles of the sides at odd places
        S = [tuple(x if x == 'o' else str(x[1]).zfill(3) for x in t) for t in cone(n)]
        f = {str(k).zfill(3): h[k] for k in range(2*n)}; f['o'] = h[2*n]
        D = travel(S, f, [str(2*i).zfill(3) for i in range(n)]); return {(i, j): D[str(2*i).zfill(3), str(2*j).zfill(3)] for i in range(n) for j in range(n)}
    low = None
    for h in itertools.product(range(3), repeat=9):
        D = run(4, h); assert four(D, range(4)); r = ratio(D, 4)
        if r is not None and (low is None or r < low): low = r
    assert low == 2; rnd = random.Random(1); seen = []
    for n in range(5, 9):
        m = None
        for _ in range(1500):
            D = run(n, [rnd.randint(0, 6) if k == 2*n or k % 2 else rnd.randint(3, 9) for k in range(2*n+1)]); assert four(D, range(n)); r = ratio(D, n)
            if r is not None: assert r >= best(n); m = r if m is None else min(m, r)
        seen.append(f"{n}: smallest seen {m}, formula {best(n)}")
    print("2. filled square, all 19683 readings with heights 0,1,2 on a cone with rim 8: least factor 2. Random readings,", "; ".join(seen), flush=True)

# 3. Block graphs. Every filled triangle gets the same reading: 1 at corners, 0 on the lines joining the middles of its sides.
def cover(n, E, T, L=6):
    """paths of at most L edges from each start, up to cancelling and up to filled triangles"""
    nb = defaultdict(list)
    for a, b in E: nb[a].append(b); nb[b].append(a)
    T = set(map(frozenset, T))
    for s in range(n):
        up = {}; lev = [(s,)]; allp = []
        for _ in range(L+1): allp += lev; lev = [p+(b,) for p in lev for b in nb[p[-1]]]
        for p in allp: up[p] = p
        def find(x):
            while up[x] != x: up[x] = up[up[x]]; x = up[x]
            return x
        for p in allp:                                   # replace the last two steps; closure under longer paths follows from the loop below
            if len(p) > 2:
                a, b, c = p[-3:]
                if a == c: up[find(p)] = find(p[:-2])
                elif frozenset((a, b, c)) in T: up[find(p)] = find(p[:-2]+(c,))
        changed = True
        while changed:                                   # equal classes stay equal after one more step
            changed = False; rep = {}
            for p in allp:
                if len(p) > 1:
                    k = (find(p[:-1]), p[-1]); q = rep.setdefault(k, p)
                    if find(q) != find(p): up[find(p)] = find(q); changed = True
        adj = defaultdict(set)
        for p in allp:
            if len(p) > 1: a, b = find(p[:-1]), find(p); adj[a].add(b); adj[b].add(a)
        yield find((s,)), adj, {find(p): p[-1] for p in allp}, T
def dist(adj, s, R=99):
    d = {s: 0}; q = deque([s])
    while q:
        x = q.popleft()
        if d[x] < R:
            for y in adj[x]:
                if y not in d: d[y] = d[x]+1; q.append(y)
    return d
def classwise(n, E, T):
    """(four-point condition, exactness of the standard reading), both within distance 2 of each start in the universal cover"""
    ok = ex = True
    for s, adj, lab, TT in cover(n, E, T):
        B = [x for x, r in dist(adj, s, 2).items()]; D = {}; up = {}
        def find(x):
            while up.setdefault(x, x) != x: x = up[x]
            return x
        for x in list(adj):
            for y, z in C(adj[x], 2):
                if z in adj[y] and frozenset((lab[x], lab[y], lab[z])) in TT:
                    up[find(frozenset((x, y)))] = find(frozenset((x, z))); up[find(frozenset((x, y)))] = find(frozenset((y, z)))
        star = defaultdict(set)                          # seat - zero component - seat
        for x in list(adj):
            for y in adj[x]: c = ('c', find(frozenset((x, y)))); star[x].add(c); star[c].add(x)
        for x in B:
            d = dist(adj, x); g = dist(star, x)
            for y in B: D[x, y] = d[y]; ex &= g[y] == 2*d[y]
        ok &= four(D, B)
    return ok, ex
def blocks():
    V = range(4); E = list(C(V, 2)); T = list(C(V, 3)); res = [[classwise(4, E, t)[0] for t in C(T, k)] for k in range(5)]
    assert [set(r) for r in res] == [{True}, {True}, {False}, {True}, {True}]
    print("3. complete graph on 4 states with k triangles filled, universal cover a block graph: k=0 yes, 1 yes, 2 NO, 3 yes, 4 yes")
    num = bad = 0
    for n in (3, 4):
        allE = list(C(range(n), 2))
        for m in range(n-1, len(allE)+1):
            for E in C(allE, m):
                if len(dist({v: {a+b-v for a, b in E if v in (a, b)} for v in range(n)}, 0)) < n: continue
                F = [t for t in C(range(n), 3) if all(e in E for e in C(t, 2))]
                for k in range(len(F)+1):
                    for T in C(F, k): a, b = classwise(n, E, T); assert a == b; num += 1; bad += not a
    print(f"   all {num} connected labelled graphs on 3 and 4 states with any triangles filled: the standard reading is exact class by class exactly when the cover obeys the four-point condition ({bad} fail)")
    # the plain distance between states, K4 with two triangles filled
    S = []; f = {}; name = lambda *x: ''.join(map(str, sorted(x)))
    for t in ((0, 1, 2), (1, 2, 3)):
        m = [name(a, b) for a, b in C(t, 2)]; S.append(tuple(m)); S += [(name(a), *[x for x in m if str(a) in x]) for a in t]
    S.append(('0', '03', 'x')); S.append(('03', '3', 'y'))     # the open edge 03, thickened by two flaps
    for t in S:
        for a in t: f[a] = 1 if len(a) == 1 and a.isdigit() else 0
    D = travel(S, f, list('0123')); assert all(D[a, b] == 2 for a in '0123' for b in '0123' if a != b)
    print("   K4 with triangles 012 and 123 filled: one reading gives every distance between states exactly (2 units each), although the cover is not a block graph")
    for n in range(3, 9):                                  # one state, a^n filled: the cover is an n-cycle with n discs on it
        D = {(i, j): cyc(n, i, j) for i in range(n) for j in range(n)}; assert four(D, range(n)) == (n == 3)
    print("   one state with a^n filled: the cover is an n-cycle, a block graph only for n <= 3, while the only distance is 0")

# 4. Two readings: a potential that changes no faster than the LARGER of the two readings proves the lower bound.
def faces(S): return {frozenset(c) for s in S for k in range(1, len(s)+1) for c in C(s, k)}
def two():
    rnd = random.Random(2); num = simp = 0; cases = [[(0,)], [(0, 1)], [(0, 1, 2)], [(0, 1, 2, 3)], [tuple(range(5))], [(0, 1, 2), (2, 3), (3, 4), (2, 4)], [(9, i, (i+1) % 8) for i in range(8)]]
    while len(cases) < 30:
        n = rnd.randint(3, 6); S = [tuple(rnd.sample(range(n), rnd.randint(2, min(4, n)))) for _ in range(rnd.randint(2, 5))]; V = {v for s in S for v in s}
        if len(dist({v: {w for s in S if v in s for w in s}-{v} for v in V}, next(iter(V)))) == len(V): cases.append(S)
    for S in cases:
        K = faces(S); V = [next(iter(s)) for s in K if len(s) == 1]; adj = {v: {w for s in K if len(s) == 2 and v in s for w in s if w != v} for v in V}
        d = {v: dist(adj, v) for v in V}
        def dd(x, s): a = tuple(s); return Q(d[x][a[0]]) if len(a) == 1 else Q(min(d[x][a[0]]+d[x][a[1]]+1, 2*d[x][a[0]]+1, 2*d[x][a[1]]+1), 2)
        N = Q(max(max(r.values()) for r in d.values())+1, 2)   # 2N is at least the diameter of the whole graph, midpoints included
        flags = {frozenset(frozenset(p[:k]) for k in range(1, len(p)+1)) for s in S for p in itertools.permutations(s)}; J = faces(flags)
        bar = {}                                               # J: simplices of sd K. Its part in K^1: chains of faces with at most 2 corners
        for s in J:
            c = [v for v in s if len(v) <= 2]; bar[s] = (c, Q(sum(len(v) == 2 for v in c), 2*len(c)) if c else Q(0), Q(0) if len(c) == len(s) else N)
        for x in V:
            num += 1
            pot = {s: sum(dd(x, v) for v in c)/len(c) for s, (c, _, _) in bar.items() if c}
            for s in J:
                for t in J:
                    if s < t and bar[s][0]:                    # edges of sd J in the collar; the retraction keeps each simplex in one half edge
                        assert len(bar[t][0]) <= 2 and abs(pot[s]-pot[t]) == abs(bar[s][1]-bar[t][1]); simp += 1
                    if s < t and not bar[s][0] and not bar[t][0]: assert bar[s][2] == bar[t][2] == N
            for y in V: assert min(max(dd(x, {y}), 0), 2*N) == d[x][y]
    print(f"4. two readings: the potential certificate holds on {len(cases)} complexes of dimension 0 to 4, {num} starts, {simp} edges. It bounds even the larger of the two variations from below by the distance")

# 5. Directed prices.
def directed():
    p = lambda x, y: max(y-x, 0)                              # interval, reading = position, price 1 up and 0 down
    L, a, b = p(0, 2)+p(1, 3), p(0, 1)+p(2, 3), p(1, 2)+p(3, 0); assert (L, a, b) == (4, 2, 1)
    print("5. directed price on a line with states 0,1,2,3: d(0,2)+d(1,3)=4 but d(0,1)+d(2,3)=2 and d(1,2)+d(3,0)=1, so the directed price breaks the four-point inequality")
    rnd = random.Random(3); n = br = 0
    for _ in range(150):
        k = 4; S = [t for x in range(k) for y in range(k) for t in (((x, y), (x+1, y), (x+1, y+1)), ((x, y), (x, y+1), (x+1, y+1)))]
        f = {v: rnd.randint(0, 8) for t in S for v in t}; P = rnd.sample(sorted(f), 4); D = travel(S, f, P); u, w = rnd.randint(0, 5), rnd.randint(0, 5)
        R = {(x, y): Q((u+w)*D[x, y]+(u-w)*(f[y]-f[x]), 2) for x in P for y in P}
        assert four({(x, y): R[x, y]+R[y, x] for x in P for y in P}, P); n += 1
        br += any(R[a, c]+R[b, d] > max(R[a, b]+R[c, d], R[b, c]+R[d, a]) for a, b, c, d in itertools.permutations(P))
    assert br; print(f"   random readings on a filled square: the two-way price obeyed the inequality in all {n} cases, the one-way price broke it in {br}")

# 6. Window lemma behind minimum_travel. Chains q1,..,qN with qi in Pi and steps in a box. Components with b1 = 0 must have no homology at all.
def axis(N, m):
    """cells of [0,m]^N cut by x_i in Z and x_i - x_j in Z, as frozensets of integer corners"""
    top = {frozenset(tuple(c[i]+(i in p[:k]) for i in range(N)) for k in range(N+1)) for c in itertools.product(range(m), repeat=N) for p in itertools.permutations(range(N))}
    return faces(top)
def homology(cells):
    """Betti numbers over F2 of each component; a cell is a pair of simplices"""
    idx = sorted(cells, key=lambda c: len(c[0])+len(c[1])); num = {c: i for i, c in enumerate(idx)}; up = list(range(len(idx)))
    def find(x):
        while up[x] != x: up[x] = up[up[x]]; x = up[x]
        return x
    bd = []
    for (s, t) in idx:
        b = {num[s-{v}, t] for v in s if len(s) > 1} | {num[s, t-{v}] for v in t if len(t) > 1}; bd.append(b)
        for y in b: up[find(num[s, t])] = find(y)
    low = {}; paired = set(); dim = [len(s)+len(t)-2 for s, t in idx]
    for i, b in enumerate(bd):
        b = set(b)
        while b and max(b) in low: b ^= low[max(b)]
        if b: low[max(b)] = b; paired |= {i, max(b)}
    H = defaultdict(lambda: [0]*9)
    for i in range(len(idx)):
        H[find(i)]
        if i not in paired: H[find(i)][dim[i]] += 1
    return list(H.values())
def window():
    rnd = random.Random(4); seen = defaultdict(int); tot = 0
    for N, m, runs in ((2, 3, 60), (3, 2, 16)):
        A = axis(N, m); cell1 = [(a,) for a in range(m+1)]+[(a, a+1) for a in range(m)]; cells2 = [(a, b) for a in cell1 for b in cell1]
        pr = {s: [tuple(sorted({v[i] for v in s})) for i in range(N)] for s in A}; df = {s: [(min(v[i+1]-v[i] for v in s), max(v[i+1]-v[i] for v in s)) for i in range(N-1)] for s in A}
        for _ in range(runs):
            P = []
            for _ in range(N):
                top = [c for c in cells2 if len(c[0])+len(c[1]) >= 3]; ch = rnd.sample(top, rnd.randint(len(top)//3, len(top)*3//4)) if m == 2 else [c for c in cells2 if len(c[0])+len(c[1]) == 4 and rnd.random() < .75]
                if m == 3 and rnd.random() < .5: ch = [c for c in cells2 if len(c[0])+len(c[1]) == 4 and c != ((1, 2), (1, 2))]      # a ring
                P.append({c for c in cells2 if any(set(c[0]) <= set(t[0]) and set(c[1]) <= set(t[1]) for t in ch)})
            box = []
            for _ in range(N-1):
                a, b = sorted((rnd.randint(-m, m), rnd.randint(-m, m))); c, d = sorted((rnd.randint(-m, m), rnd.randint(-m, m))); box.append(((a, b), (c, d)))
            fit = [[s for s in A if all(box[i][k][0] <= df[s][i][0] and df[s][i][1] <= box[i][k][1] for i in range(N-1))] for k in (0, 1)]
            Y = {(s, t) for s in fit[0] for t in fit[1] if all((pr[s][i], pr[t][i]) in P[i] for i in range(N))}
            for h in homology(Y):
                tot += 1; seen[N, tuple(h[:N+2])] += 1; assert h[0] == 1 and not any(h[N+1:]) and (h[1] or not any(h[1:]))
    big = {k: v for k, v in seen.items() if sum(k[1][2:])}
    assert big; print(f"6. window lemma: {tot} components for 2 and 3 gates. No homology above the number of gates, and every component with b1 = 0 has none at all. Components with b2 or more occurred: {sum(big.values())}")

if sys.argv[1:2] == ['trees']: trees(int(sys.argv[2]), 12)
else: trees(7, 9); discs(); blocks(); two(); directed(); window()
