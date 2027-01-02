"""Scratch: counted-length obstruction search on Q_n (n=4 all sets)."""
import itertools, sys, time

def proj_masks(n, k):
    return [c for c in itertools.combinations(range(n), k)]

def proj(x, tau):
    v = 0
    for t, i in enumerate(tau):
        v |= ((x >> i) & 1) << t
    return v

def closure(S, n, k):
    """S: iterable of points. Returns set cl_k(S)."""
    S = list(S)
    taus = proj_masks(n, k) if n >= k else [tuple(range(n))]
    allowed = [set(proj(s, t) for s in S) for t in taus]
    out = set()
    for z in range(1 << n):
        if all(proj(z, t) in a for t, a in zip(taus, allowed)):
            out.add(z)
    return out

def neighbors(x, n):
    for i in range(n):
        yield x ^ (1 << i)

def bfs(R, s, n):
    d = {s: 0}
    q = [s]
    for x in q:
        for y in neighbors(x, n):
            if y in R and y not in d:
                d[y] = d[x] + 1
                q.append(y)
    return d

def shortest_paths(R, x, y, n, dist_from_y):
    # enumerate vertex lists of shortest paths x->y
    out = []
    def rec(p):
        u = p[-1]
        if u == y:
            out.append(list(p)); return
        for v in neighbors(u, n):
            if v in R and dist_from_y.get(v, 10**9) == dist_from_y[u] - 1:
                p.append(v); rec(p); p.pop()
    rec([x])
    return out

def counted_least_ok(R, n, k=3, want_witness=False):
    R = set(R)
    dist = {y: bfs(R, y, n) for y in R}
    bad = []
    for x in R:
        for y in R:
            if y <= x or y not in dist[x]:
                continue
            ok = False
            for P in shortest_paths(R, x, y, n, dist[y]):
                if closure(P, n, k) <= R:
                    ok = True; break
            if not ok:
                if not want_witness:
                    return False
                bad.append((x, y))
    return (not bad) if not want_witness else bad

def is_csp(R, n, k=3):
    return closure(R, n, k) == set(R)

if __name__ == "__main__":
    n = 4
    t = time.time()
    fails = []
    for m in range(1, 1 << (1 << n)):
        R = [x for x in range(1 << n) if (m >> x) & 1]
        if is_csp(R, n):
            continue
        if not counted_least_ok(R, n):
            fails.append(R)
    print("n=4 non-3CSP sets failing counted-least:", len(fails), time.time() - t)
    fails.sort(key=len)
    for R in fails[:10]:
        print(len(R), [format(x, '04b')[::-1] for x in R])
