import itertools,numpy as np
from scipy.optimize import linprog
pats=list(itertools.product('LNH',repeat=5))
def runs(p,w):
    s=[p[x] for x in w if p[x]!='N'];r=0;prev='L'
    for c in s:
        if c=='H' and prev=='L': r+=1
        prev=c
    return r
def red(n):
    def rec(w):
        if len(w)==n: yield tuple(w);return
        for x in range(5):
            if not w or w[-1]!=x: yield from rec(w+[x])
    return list(rec([]))
W=(0,1,2,3,4,1,0)
ws=red(1)+red(3)+red(5)+[W]
M=np.array([[runs(p,w) for w in ws] for p in pats],float)
def solve(wit):
    b=np.array([wit(p) for p in pats],float)
    n=len(ws);rng=np.random.default_rng(1)
    c=np.array([len(w) for w in ws])+rng.random(n)*.1
    r=linprog(np.concatenate([c,c]),A_eq=np.hstack([M,-M]),b_eq=b,method='highs')
    assert r.status==0,r.message
    y=r.x[:n]-r.x[n:]
    out=[(ws[i],y[i]) for i in np.nonzero(abs(y)>1e-7)[0]]
    return out
def W2(F):
    G=[a for a in range(1,5) if a not in F]
    def w(p):
        if any(p[a]!='N' for a in F): return 0
        if len(G)==2: return int((p[0]=='H' and p[G[0]]==p[G[1]]=='L') or (p[0]=='L' and p[G[0]]==p[G[1]]=='H'))
        return int(p[0]=='H' and p[G[0]]=='L')
    return w
for F in list(itertools.combinations(range(1,5),2))+list(itertools.combinations(range(1,5),3)):
    o=solve(W2(F));print(F,len(o),o)
