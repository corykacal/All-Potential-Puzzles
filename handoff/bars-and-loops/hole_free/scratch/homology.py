"""Mod 2 Betti numbers of random machines. argv: seed trials N mode(sizes up to) """
import sys,random
from itertools import product,combinations
sys.path.insert(0,'../lab')
import hole_free_bars as B
def rank(rows):
    piv={};r=0
    for v in rows:
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h]
            else: piv[h]=v;r+=1;break
    return r
def betti(P):
    n=len(next(iter(P))) if P else 0
    cells=[[] for _ in range(n+1)]
    for p in P:
        up=[k for k in range(n) if p[:k]+(p[k]+1,)+p[k+1:] in P]
        for r in range(len(up)+1):
            for ax in combinations(up,r):
                if all(tuple(v+(k in c) for k,v in enumerate(p)) in P for m in range(r+1) for c in combinations(ax,m)): cells[r].append((p,ax))
    idx=[{c:i for i,c in enumerate(l)} for l in cells]
    rk=[0]*(n+2)
    for r in range(1,n+1):
        rows=[]
        for p,ax in cells[r]:
            v=0
            for a in ax:
                rest=tuple(b for b in ax if b!=a)
                v^=1<<idx[r-1][p,rest]; v^=1<<idx[r-1][p[:a]+(p[a]+1,)+p[a+1:],rest]
            rows.append(v)
        rk[r]=rank(rows)
    return [len(cells[r])-rk[r]-rk[r+1] for r in range(n+1)],[len(c) for c in cells]
def face(rng,a,b,pr,fill):
    R={q for q in product(range(a),range(b)) if rng.random()<pr}
    if fill:
        for g in B.loose_cells(a,b,R): R|=g
    return R
if __name__=='__main__':
    seed,T,N,S=map(int,sys.argv[1:5]);free=int(sys.argv[5]) if len(sys.argv)>5 else 1   # bars >= free are pairwise hole-free
    rng=random.Random(seed);from collections import Counter;cnt=Counter()
    for t in range(T):
        sz=tuple(rng.randint(3,S) for _ in range(N));pr=rng.choice((.8,.87,.93))
        rules={(i,j):face(rng,sz[i],sz[j],pr,i>=free) for i,j in combinations(range(N),2)}
        P=B.legal((sz,rules))
        if not P: continue
        b,c=betti(P);cnt[tuple(b[1:])]+=1
        if any(b[2:]): print('b2>0',sz,b,{k:sorted(set(product(range(sz[k[0]]),range(sz[k[1]])))-v) for k,v in rules.items()});
    print(N,S,'bars from',free,'on are hole-free',sorted(cnt.items())[:12])
