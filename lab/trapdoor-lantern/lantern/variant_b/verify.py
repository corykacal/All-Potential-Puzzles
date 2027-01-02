"""Independent re-check (shares no code with lanternb.js). Explicit-state BFS from the JSON grooves,
one-part-deleted runs, and a sub-step flood that allows any parts to move together."""
import json, sys, itertools, time
from collections import deque
def load(p):
    J = json.load(open(p)); E = [set(frozenset(map(tuple, e)) for e in z["edges"]) for z in J["mazes"]]
    return J, E
def nbrs(s, E, A, N, R, W, B):
    w, b = s[:W], s[W:]
    for i in range(W):
        for d in (1, -1):
            if all(frozenset({((A[j]-w[i]) % N, b[j]), ((A[j]-w[i]-d) % N, b[j])}) in E[i] for j in range(B)):
                yield (i, d), s[:i] + ((w[i]+d) % N,) + s[i+1:]
    for j in range(B):
        for d in (1, -1):
            if 0 <= b[j]+d < R and all(frozenset({((A[j]-w[i]) % N, b[j]), ((A[j]-w[i]) % N, b[j]+d)}) in E[i] for i in range(W)):
                yield (W+j, d), s[:W+j] + (b[j]+d,) + s[W+j+1:]
def graph(src, E, A, N, R):
    W, B = len(E), len(A); G = {}; q = deque(src)
    while q:
        s = q.popleft()
        if s in G: continue
        G[s] = dict(nbrs(s, E, A, N, R, W, B)); q.extend(t for t in G[s].values() if t not in G)
    return G
def dist(G, src, goal, hand):
    D = {s: 0 for s in src}; q = deque(src)
    while q:
        s = q.popleft()
        if goal(s): return D[s]
        for mv, t in G[s].items():
            seen = {s}
            while t not in seen:
                seen.add(t)
                if t not in D: D[t] = D[s]+1; q.append(t)
                if not hand or mv not in G[t]: break
                t = G[t][mv]
    return -1
def continuous(E, A, N, R, W, B, K=3):
    """Each groove link cut in K sub-steps (3-5 mm each, far above the 0.3 mm slack). Any set of parts may move at once."""
    def ok(c, r):                          # pin centre on an open groove centreline
        c %= N*K; a, x = divmod(c, K); b, y = divmod(r, K)
        if x and y: return None
        if x: return frozenset({(a, b), ((a+1) % N, b)})
        if y: return frozenset({(a, b), (a, b+1)})
        return ()
    def legal(s):
        for i in range(W):
            for j in range(B):
                e = ok(A[j]*K - s[i], s[W+j])
                if e is None or (e and e not in E[i]): return False
        return True
    st = tuple([0]*(W+B)); seen = {st}; q = deque([st]); mv = [m for m in itertools.product((-1, 0, 1), repeat=W+B) if any(m)]
    while q:
        s = q.popleft()
        for m in mv:
            t = tuple((s[i]+m[i]) % (N*K) if i < W else s[i]+m[i] for i in range(W+B))
            if t in seen or any(not 0 <= x <= (R-1)*K for x in t[W:]) or not legal(t): continue
            seen.add(t); q.append(t)
    return {tuple(x//K for x in s) for s in seen if all(x % K == 0 for x in s)}, len(seen)
bad = 0
for p in sys.argv[1:]:
    J, E = load(p); A, N, R = J["barAngles"], J["columns"], J["rows"]; W, B = len(E), len(A); S = J["stats"]
    G = graph([(0,)*(W+B)], E, A, N, R); ups = [s for s in G if all(x == 0 for x in s[W:])]; g = lambda W: (lambda s: all(x == R-1 for x in s[W:]))
    got = dict(hand=dist(G, ups, g(W), True), clicks=dist(G, ups, g(W), False), component=len(G))
    rw, rb = [], []
    for i in range(W):
        u = list({s[:i]+s[i+1:] for s in ups}); E2 = E[:i]+E[i+1:]; rw.append(dist(graph(u, E2, A, N, R), u, g(W-1), True))
    for j in range(B):
        u = list({s[:W+j]+s[W+j+1:] for s in ups}); A2 = A[:j]+A[j+1:]; rb.append(dist(graph(u, E, A2, N, R), u, g(W), True))
    C, n = continuous(E, A, N, R, W, B)
    checks = {k: got[k] == S[k] for k in got}; checks["removal"] = dict(wheels=rw, bars=rb) == S["removalHand"]; checks["substep flood = grid component"] = C == set(G)
    bad += not all(checks.values()); print(p, got, "removal", rw, rb, "substates", n, checks)
print("ALL AGREE" if not bad else "MISMATCH"); sys.exit(bool(bad))
