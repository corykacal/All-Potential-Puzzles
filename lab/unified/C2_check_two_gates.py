"""Check a consequence of the window lemma.  P1,P2: random unions of closed grid cells in a planar
n x n grid, every component simply connected.  Y={(a,b) in P1xP2 : |b-a|_inf<=1}.
The lemma makes pi_1(Y) free and Y aspherical, so H_2=H_3=H_4=0.  Computed over F_2 exactly.
Control: with holes allowed in P1,P2, H_2 may be nonzero (tori); H_3, H_4 must still vanish
(free-by-free groups have cohomological dimension at most 2)."""
import random, itertools, sys
from collections import Counter
def rank(rows):
    piv={};r=0
    for v in rows:
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h]
            else: piv[h]=v; r+=1; break
    return r
def betti(cells,bd,dim):
    by={}
    for c in cells: by.setdefault(dim(c),[]).append(c)
    top=max(by) if by else -1; rk={0:0}
    for d in range(1,top+1):
        ix={c:i for i,c in enumerate(by.get(d-1,[]))}
        rk[d]=rank([sum(1<<ix[f] for f in bd(c)) for c in by.get(d,[])])
    rk[top+1]=0
    return [len(by.get(d,[]))-rk[d]-rk[d+1] for d in range(top+1)]
def iv(c): return [] if c%2==0 else [c-1,c+1]           # 1D cell code: even=point, odd=open unit interval
def pairs(n):
    """cells of {(a,b) in [0,n]^2: |b-a|<=1}, all unit squares cut by their a+const=b diagonal.
    Cell = frozenset of integer vertices (simplex)."""
    S=set()
    for i in range(n+1):
        for j in range(n+1):
            for t in ([(i,j),(i+1,j),(i+1,j+1)],[(i,j),(i,j+1),(i+1,j+1)]):
                if all(0<=x<=n and 0<=y<=n and abs(x-y)<=1 for x,y in t):
                    for k in (1,2,3):
                        for s in itertools.combinations(t,k): S.add(frozenset(s))
    return S
def proj(s,k):
    v=sorted({p[k] for p in s}); return v[0]+v[-1]      # 2i for a point, 2i+1 for an interval
def planar(n,rng,density,holes):
    while True:
        P=set()
        for x in range(2*n+1):
            for y in range(2*n+1):
                if rng.random()<density[(x%2)+(y%2)]:
                    for u in [x]+iv(x):
                        for v in [y]+iv(y): P.add((u,v))
        if not P: continue
        b=betti(P,lambda c:[(u,c[1]) for u in iv(c[0])]+[(c[0],v) for v in iv(c[1])],lambda c:c[0]%2+c[1]%2)
        if holes or len(b)<2 or b[1]==0: return P
def run(n,trials,seed):
    rng=random.Random(seed); S=pairs(n); info=[(s,proj(s,0),proj(s,1)) for s in S]
    for holes in (False,True):
        seen=Counter();H1=0
        for _ in range(trials):
            den=rng.choice([(.3,.3,.3),(.2,.5,.1),(.1,.3,.5),(.5,.6,.0)])
            P1=planar(n,rng,den,holes);P2=planar(n,rng,den,holes)
            Y=[(s,t) for s,a,b in info for t,c,d in info if (a,c) in P1 and (b,d) in P2]
            if not Y: continue
            def bd(c):
                s,t=c;o=[]
                if len(s)>1:o+=[(s-{p},t) for p in s]
                if len(t)>1:o+=[(s,t-{p}) for p in t]
                return o
            b=betti(Y,bd,lambda c:len(c[0])+len(c[1])-2)+[0]*5
            assert b[3]==b[4]==0,b
            if not holes: assert b[2]==0,b
            seen[b[2]>0]+=1; H1+=b[1]>0
        print("holes allowed" if holes else "simply connected","cases",sum(seen.values()),"with H1",H1,"with H2",seen[True])
run(int(sys.argv[1]),int(sys.argv[2]),1)
