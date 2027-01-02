"""Periodic-graph column search. Columns = circulations (mod translation) on a Z-periodic graph.
Rate estimate = log2 M(Delta)/cost, Delta ~ gcd of maximal minors (we use min-M over minors = upper bound)."""
import itertools, math, sys, numpy as np
from collections import defaultdict

def cycles(vp, E, Lmax):
    # E: list of (u,w,s). adjacency: from (u,n) via edge i forward to (w,n+s) sign +1, backward sign -1
    adj = defaultdict(list)
    for i,(u,w,s) in enumerate(E):
        adj[u].append((i, w, s, 1)); adj[w].append((i, u, -s, -1))
    found = {}
    for u0 in range(vp):
        start = (0, u0)
        def dfs(cur, path, used, visited):
            n, u = cur
            for (i, w, s, sg) in adj[u]:
                nxt = (n+s, w)
                if (i, n if sg==1 else n+s) in used: continue
                if nxt == start and len(path) >= 2:
                    circ = path + [(i, n if sg==1 else n+s, sg)]
                    if len(circ) >= 3: add(circ)
                    continue
                if nxt in visited or nxt < start or len(path)+1 >= Lmax: continue
                key=(i, n if sg==1 else n+s)
                dfs(nxt, path+[(i, key[1], sg)], used|{key}, visited|{nxt})
        def add(circ):
            f = {}
            for (i, n, sg) in circ: f[(i,n)] = f.get((i,n),0)+sg
            c = canon(f)
            if c: found[c] = 1
        dfs(start, [], frozenset(), {start})
    return [dict(c) for c in found]

def canon(f):
    f = {k:v for k,v in f.items() if v}
    if not f: return None
    m = min(n for (i,n) in f)
    g = tuple(sorted(((i,n-m),v) for (i,n),v in f.items()))
    h = tuple(sorted(((i,n-m),-v) for (i,n),v in f.items()))
    return min(g,h)

def combos(cyc, Nmax, maxterms):
    out = {}
    base = [canon(c) for c in cyc]
    for c in base: out[c]=1
    # add pairs (with relative shifts) and repeats
    cur = list(out)
    for t in range(1, maxterms):
        new = {}
        for a in cur:
            fa = dict(a); na = sum(abs(v) for v in fa.values())
            for b in base:
                fb = dict(b); nb = sum(abs(v) for v in fb.values())
                if na+nb > Nmax+ 2*min(na,nb): pass
                for sh in range(-4, 5):
                    for sg in (1,-1):
                        g = dict(fa)
                        for (i,n),v in fb.items(): g[(i,n+sh)] = g.get((i,n+sh),0)+sg*v
                        c = canon(g)
                        if c and sum(abs(v) for _,v in c) <= Nmax and c not in out: new[c]=1
        out.update(new); cur = list(new)
    return [dict(c) for c in out]

def mahler_log2(p):
    p = np.trim_zeros(np.array(p, dtype=float))
    if len(p)==0: return -1e9
    if len(p)==1: return math.log2(abs(p[0]))
    r = np.roots(p[::-1])
    return math.log2(abs(p[-1])) + sum(math.log2(max(1,abs(z))) for z in r)

def polymat(cols, ne):
    # F[e][j] = poly (list) in v with offset 0 at min shift over all
    F = [[defaultdict(int) for _ in cols] for _ in range(ne)]
    for j,c in enumerate(cols):
        for (i,n),v in c.items(): F[i][j][n]+=v
    return F

def pmul(a,b):
    r=defaultdict(int)
    for i,x in a.items():
        for j,y in b.items(): r[i+j]+=x*y
    return r
def padd(a,b,s=1):
    r=defaultdict(int,a)
    for j,y in b.items(): r[j]+=s*y
    return r
def det(M):
    n=len(M)
    if n==1: return M[0][0]
    res=defaultdict(int)
    for j in range(n):
        sub=[row[:j]+row[j+1:] for row in M[1:]]
        res=padd(res,pmul(M[0][j],det(sub)),1 if j%2==0 else -1)
    return res
def tolist(p):
    p={k:v for k,v in p.items() if v}
    if not p: return []
    lo=min(p); hi=max(p)
    return [p.get(k,0) for k in range(lo,hi+1)]
def v2content(p):
    g=0
    for x in p: g=math.gcd(g,x)
    v=0
    while g and g%2==0: g//=2; v+=1
    return v

def evaluate(cols, ne, r):
    F = polymat(cols, ne)
    L = [sum(abs(v) for j in range(len(cols)) for v in F[e][j].values()) for e in range(ne)]
    cost = sum(max(0,x-2) for x in L)
    best = None
    for S in itertools.combinations(range(ne), r):
        d = tolist(det([F[e] for e in S]))
        if not d: continue
        lm = mahler_log2(d) - v2content(d)
        if best is None or lm < best[0]: best = (lm, d, S)
    return cost, L, best
