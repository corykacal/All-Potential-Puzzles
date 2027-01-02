import itertools, time
W = [(0,0),(1,0),(0,1),(1,1)]
X, Y = (1,0), (0,1); NEG = lambda d: (-d[0], -d[1])
def table(dirs, W):
    """all pushes between states (setting, place of the rod), with the number of plates that move"""
    S = [(s, p) for s in itertools.product((0,1), repeat=len(dirs)) for p in range(len(W))]
    T = []
    for s, p in S:
        row = []
        for k, (t, q) in enumerate(S):
            for D in (X, NEG(X), Y, NEG(Y)):
                moves = [(W[q][0]-W[p][0], W[q][1]-W[p][1])] + [((b-a)*d[0], (b-a)*d[1]) for a, b, d in zip(s, t, dirs)]
                if all(m in ((0,0), D) for m in moves) and (s, p) != (t, q):
                    row.append((k, sum(a != b for a, b in zip(s, t)))); break
        T.append(row)
    return S, T
def reach(S, T, alive, a):
    D = {a: 0}; layers = [[a], [], [], []]; 
    for c in range(4):
        for v in layers[c]:
            if D[v] != c: continue
            for w, m in T[v]:
                if alive >> w & 1 and D.get(w, 9) > c+m and c+m < 4: D[w] = c+m; layers[c+m].append(w)
    return D
def exact(S, T, alive, bad):
    first = next(k for k in range(len(S)) if alive >> k & 1)
    for v in reach(S, T, alive, first):
        best = {}
        for w, c in reach(S, T, alive, v).items(): best[S[w][0]] = min(c, best.get(S[w][0], 9))
        if len(best) != 7 or any(c != sum(a != b for a, b in zip(s, S[v][0])) for s, c in best.items()): return False
    return True
def search(dirs, W=W):
    S, T = table(dirs, W); n = len(W); full = (1 << n)-1; found = 0; sample = None
    opts = []
    for d in dirs:
        rel = sorted(set(W) | {(x-d[0], y-d[1]) for x, y in W}); o = []
        for m in range(1 << len(rel)):
            C = {r for k, r in enumerate(rel) if m >> k & 1}
            o.append((sum(1 << k for k, p in enumerate(W) if p in C), sum(1 << k for k, p in enumerate(W) if (p[0]-d[0], p[1]-d[1]) in C)))
        opts.append(o)
    for O in range(1, 1 << n):
        sets = [sorted({(a & O, b & O) for a, b in o}) for o in opts]
        for a in sets[0]:
            for b in sets[1]:
                if not (a[1] & b[1] and a[1] & b[0] and a[0] & b[1] and a[0] & b[0]): continue
                for c in sets[2]:
                    if a[0] & b[0] & c[0]: continue
                    F = [a[s] & b[t] & c[u] for s in (0,1) for t in (0,1) for u in (0,1)]
                    if not all(F[1:]): continue
                    alive = sum(f << n*k for k, f in enumerate(F))
                    if exact(S, T, alive, 0): found += 1; sample = sample or (O, a, b, c)
    return found, sample
t0 = time.time()
for name, dirs in [("xxx", (X,X,X)), ("xx-x", (X,X,NEG(X))), ("xxy", (X,X,Y)), ("x-xy", (X,NEG(X),Y))]:
    print(name, search(dirs), round(time.time()-t0, 1))
