# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import heapq, itertools, random, time
def trio(rule):
    """three names of which the first two have the same sign"""
    r = list(rule)
    if len(r) == 1: (a, s), = r; return a, a, a, s, s
    if len(r) == 2:
        (a, s), (b, t) = r
        return (a, b, b, s, s) if s == t else (a, a, b, s, t)
    for k in range(3):
        (a, s), (b, t) = [r[m] for m in range(3) if m != k]
        if s == t: return a, b, r[k][0], s, r[k][1]
def box(N, trios):
    M = len(trios); q = [-1 if t[3] else 1 for t in trios]
    hollow = {(x, y, z) for x in range(-1, 5*M) for y in range(-3, 4) for z in range(N)}
    hollow |= {(5*r+c, y, z) for r in range(M) for c in range(4) for y in (0, q[r]) for z in (-1, N) if y == q[r] or c < 2}
    parts = []
    for i in range(N):
        cells = {(x, y, i) for x in range(-1, 5*M) for y in range(-3, 3)}
        for r, (a, b, k, e, d) in enumerate(trios):
            p = q[r]
            for c in range(4):
                for y in ({0, -1, p, p-1} if c < 2 else {p, p-1}): cells.discard((5*r+c, y, i))
            if i == a: cells.add((5*r+1, -(not e), i))
            if i == b: cells.add((5*r, -(not e), i))
            if i == k: cells.add((5*r+2, p-(not d), i))
        parts.append(frozenset(cells))
    for r in range(M): parts.append(frozenset((5*r, 0, z) for z in range(-1, N+1)))
    for r in range(M): parts.append(frozenset((5*r+c, q[r], z) for c in (0, 1) for z in range(-1, N+1)))
    return hollow, parts, q
DIRS = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def fits(hollow, parts, state):
    seen = set()
    for cells, d in zip(parts, state):
        for c in cells:
            w = (c[0]+d[0], c[1]+d[1], c[2]+d[2])
            if w not in hollow or w in seen: return False
            seen.add(w)
    return True
def pushes(hollow, parts, state):
    """every smallest group push: one part and all it has to take along"""
    own = {}
    for p, (cells, d) in enumerate(zip(parts, state)):
        for c in cells: own[(c[0]+d[0], c[1]+d[1], c[2]+d[2])] = p
    for D in DIRS:
        hit = {}
        for p, (cells, d) in enumerate(zip(parts, state)):
            h = set()
            for c in cells:
                w = (c[0]+d[0]+D[0], c[1]+d[1]+D[1], c[2]+d[2]+D[2])
                if w not in hollow: h = None; break
                o = own.get(w, p)
                if o != p: h.add(o)
            hit[p] = h
        for p in range(len(parts)):
            group, todo = {p}, [p]
            while todo:
                h = hit[todo.pop()]
                if h is None: group = None; break
                for o in h:
                    if o not in group: group.add(o); todo.append(o)
            if group: yield D, group, tuple(tuple(a+b for a, b in zip(d, D)) if m in group else d for m, d in enumerate(state))
def legal(trios, s): return all(s[i] == e or s[j] == e or s[k] == d for i, j, k, e, d in trios)
def home(N, trios, q, state):
    M = len(trios); s = []
    for i in range(N):
        x, y, z = state[i]
        if x or z or y not in (0, 1): return None
        s.append(bool(y))
    for r, (i, j, k, e, d) in enumerate(trios):
        v, y, z = state[N+r]; c, y2, z2 = state[N+M+r]
        if z or z2 or y2 or v not in (0, 1) or c not in (0, 1, 2) or y not in (0, q[r]): return None
        if y == 0 and not (s[i] == e if v else s[j] == e): return None
        if y and not v < c: return None
        if c and s[k] != d: return None
    return tuple(s)
def seat(N, trios, q, s):
    M = len(trios); pins = []; bolts = []
    for r, (i, j, k, e, d) in enumerate(trios):
        if s[k] == d: pins.append((0, q[r], 0)); bolts.append((2, 0, 0))
        else: pins.append((1 if s[i] == e else 0, 0, 0)); bolts.append((0, 0, 0))
    return tuple((0, int(b), 0) for b in s) + tuple(pins) + tuple(bolts)
def check(N, rules):
    trios = [trio(r) for r in rules]; hollow, parts, q = box(N, trios)
    good = [s for s in itertools.product((False, True), repeat=N) if legal(trios, s)]
    count = 0
    for s in good:
        a = seat(N, trios, q, s); assert fits(hollow, parts, a)
        # puzzle distances
        D = {s: 0}; layer = [s]
        while layer:
            nxt = []
            for t in layer:
                for i in range(N):
                    u = t[:i] + (not t[i],) + t[i+1:]
                    if u not in D and legal(trios, u): D[u] = D[t]+1; nxt.append(u)
            layer = nxt
        best = {}; heap = [(0, a)]; dist = {a: 0}
        while heap:
            w, st = heapq.heappop(heap)
            if w > dist[st]: continue
            h = home(N, trios, q, st); assert h is not None, (rules, st)
            best.setdefault(h, w)
            for _, g, t in pushes(hollow, parts, st):
                c = w + sum(1 for p in g if p < N)
                if t not in dist or c < dist[t]: dist[t] = c; heapq.heappush(heap, (c, t))
        assert best == D, (rules, s, {k: (best.get(k), D.get(k)) for k in set(best) | set(D) if best.get(k) != D.get(k)})
        count = max(count, len(dist))
    return len(good), count
if __name__ == "__main__":
    t0 = time.time(); names = [None, False, True]
    rules = [tuple((i, b) for i, b in enumerate(v) if b is not None) for v in itertools.product(names, repeat=3)][1:]
    for r in rules: check(3, [r])
    print("one rule", len(rules), round(time.time()-t0, 1))
    random.seed(1)
    for _ in range(40): check(3, random.sample(rules, 2))
    print("two rules", round(time.time()-t0, 1))
    print(check(2, [((0, False), (1, True)), ((1, False), (0, True))]))
    print(check(4, [((0, True), (1, True), (2, True)), ((1, False), (2, True), (3, False))]), round(time.time()-t0, 1))
