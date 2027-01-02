"""Exact classes of positions for small puzzles made of boxes with whole-number sizes (slide mode).
Places with the same small motions, joined while this stays true.  Brute force, for checking by hand only."""
import itertools, sys
from collections import defaultdict
def weak(n):
    "all weak orders of items 0..n (item 0 = fixed), as tuples of ranks minus rank of 0"
    out=set()
    for r in itertools.product(range(n+1),repeat=n+1):
        s=sorted(set(r)); 
        if s==list(range(len(s))): out.add(tuple(x-r[0] for x in r))
    return sorted(out)
def run(parts,lo,hi,dim,scale=None,goal=None):
    """parts[0] fixed; each part = list of boxes (lo..,hi..). loose coordinates range over [lo,hi] (ints)."""
    n=len(parts)-1; W=weak(n); M=(n+1)*(4*n*(n+1))   # 1 unit = M
    step=M//(n+1)
    P=[[tuple(c*M for c in b) for b in p] for p in parts]
    pairs=[(i,j) for i in range(n+1) for j in range(i+1,n+1)]
    # obstacles for u=t_j-t_i : open boxes
    obs={}
    for i,j in pairs:
        obs[i,j]=[tuple((a[k]-b[k+dim],a[k+dim]-b[k]) for k in range(dim)) for a in P[i] for b in P[j]]
    brk={(i,j,k):sorted({v for o in obs[i,j] for v in o[k]}) for i,j in pairs for k in range(dim)}
    from functools import lru_cache
    @lru_cache(None)
    def ok(i,j,u): return not any(all(o[k][0]<u[k]<o[k][1] for k in range(dim)) for o in obs[i,j])
    def legal(t): return all(ok(i,j,tuple(t[j][k]-t[i][k] for k in range(dim))) for i,j in pairs)
    import bisect
    def face(t):
        f=[]
        for i,j in pairs:
            for k in range(dim):
                u=t[j][k]-t[i][k]; B=brk[i,j,k]; q=bisect.bisect_left(B,u)
                f.append(2*q+1 if q<len(B) and B[q]==u else 2*q)
        return tuple(f)
    Z=(0,)*dim; rng=range(lo*M,hi*M+1,step)
    dirs=list(itertools.product(W,repeat=dim))
    sig={}; up={}; rep={}
    for c in itertools.product(rng,repeat=n*dim):
        t=(Z,)+tuple(tuple(c[i*dim:(i+1)*dim]) for i in range(n))
        if not legal(t): continue
        f=face(t)
        if f in rep: continue
        rep[f]=t; s=[];g=set()
        for q,d in enumerate(dirs):
            y=tuple(tuple(t[i][k]+d[k][i] for k in range(dim)) for i in range(n+1))
            if legal(y): s.append(q); g.add(face(y))
        sig[f]=frozenset(s); up[f]=g
    par={f:f for f in rep}
    def find(f):
        while par[f]!=f: par[f]=par[par[f]]; f=par[f]
        return f
    for f in rep:
        for g in up[f]:
            if g in sig and sig[g]==sig[f]: par[find(g)]=find(f)
    # freedom: rank of directions d with T+d=T ; d in lineality iff moving there keeps signature
    cl=defaultdict(list)
    for f in rep: cl[find(f)].append(f)
    import sympy
    def freedom(f):
        t=rep[f]; rows=[]
        for d in dirs:
            y=tuple(tuple(t[i][k]+d[k][i] for k in range(dim)) for i in range(n+1))
            if legal(y):
                g=face(y)
                if g in sig and sig[g]==sig[f]: rows.append([d[k][i] for i in range(1,n+1) for k in range(dim)])
        return sympy.Matrix(rows).rank() if rows else 0
    fr={c:freedom(c) for c in cl}
    links=set()
    for f in rep:
        for g in up[f]:
            if g in rep and find(g)!=find(f): links.add((find(f),find(g)))
    cp={c:c for c in cl}
    def fc(c):
        while cp[c]!=c: c=cp[c]
        return c
    for a,b in links: cp[fc(a)]=fc(b)
    comp=defaultdict(list)
    for c in cl: comp[fc(c)].append(c)
    return dict(M=M,rep=rep,classes=cl,freedom=fr,links=links,components=comp)
def show(name,r,full=False):
    from collections import Counter
    print(name,'components',len(r['components']),'freedom counts',dict(Counter(r['freedom'].values())),'faces',len(r['rep']))
    for comp in r['components'].values():
        print('  component', dict(Counter(r['freedom'][c] for c in comp)))
        if full:
            for c in sorted(comp,key=lambda c:r['freedom'][c]):
                pt=[tuple(round(v/r['M'],3) for v in p) for p in r['rep'][c][1:]]
                print('    d=%d'%r['freedom'][c],pt,'faces',len(r['classes'][c]), 'above',sum(1 for a,b in r['links'] if a==c))
if __name__=='__main__':
    big=6
    # L tray in the plane: lanes [0,3]x[0,1] and [0,1]x[0,3]
    L=[(-2,-2,5,0),(-2,-2,0,5),(1,1,5,5),(3,-2,5,5),(-2,3,5,5)]
    sq=[(0,0,1,1)]
    show('one square in L tray',run([L,sq],0,2,2),True)
    show('two squares in L tray',run([L,sq,sq],0,2,2),True)
    T=[(-2,-2,0,4),(2,-2,4,4),(-2,-2,4,0),(-2,2,4,4)]
    show('2x2 tray, three squares',run([T,sq,sq,sq],0,1,2))
