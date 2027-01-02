# search for connected level-regular orders with three optional ranks and an unliftable multiset.
# poles 0..W-1; rank 1: x_i with up-set U_i; rank 2: y_i same up-set (x_i<y_i); rank 4: t_j with down-set V_j
import random, itertools, sys
from collections import Counter
def sdrs(U,W):
    out=[]
    def rec(i,cur):
        if i==len(U): out.append(tuple(cur)); return
        for p in U[i]:
            if p not in cur: rec(i+1,cur+[p])
    rec(0,[]); return out
def regular(p,W,rng):
    # p sets covering each of W points e times, each size W*e/p
    for e in range(1,p+1):
        if W*e%p: continue
        s=W*e//p
        if s>=W: continue
        for _ in range(3):
            pts=[w for w in range(W) for _ in range(e)]
            for _ in range(200):
                rng.shuffle(pts); S=[frozenset(pts[i*s:(i+1)*s]) for i in range(p)]
                if all(len(x)==s for x in S): yield e,S; break
def connected(W,sets):
    comp=list(range(W))
    def f(x):
        while comp[x]!=x: x=comp[x]
        return x
    for S in sets:
        S=list(S)
        for a in S[1:]: comp[f(a)]=f(S[0])
    return len({f(x) for x in range(W)})==1
def allm(p,q,W):
    # multisets of types (1?,2?,4?) with rank counts p,p,q and W poles
    res=set()
    for c in itertools.product(range(min(p,q)+1),repeat=0): pass
    for k in range(max(0,2*p-W),p+1):
        rows=(k,p-k,p-k,W-2*p+k)
        for t in itertools.product(*[range(r+1) for r in rows]):
            if sum(t)==q: res.add(tuple((r-x,x) for r,x in zip(rows,t)))
    return res
def real(U,V,W):
    A=sdrs(U,W); B={frozenset(s) for s in sdrs(V,W)}; A2=A
    down=set()
    for a in A:
        sa=set(a)
        for b in A:
            sb=set(b); down.add(tuple((p in sa)*2+(p in sb) for p in range(W)))
    res=set()
    for d in down:
        for t in B:
            c=[[0,0] for _ in range(4)]
            for p in range(W): c[{3:0,2:1,1:2,0:3}[d[p]]][p in t]+=1
            res.add(tuple(map(tuple,c)))
    return res
rng=random.Random(int(sys.argv[1])); best=0
for W in range(int(sys.argv[2]),int(sys.argv[3])):
    for p in range(1,W):
        for q in range(1,W):
            for e,U in regular(p,W,rng):
                for f,V in regular(q,W,rng):
                    if not connected(W,U+V): continue
                    M=allm(p,q,W); R=real(U,V,W)
                    assert R<=M
                    if R!=M: print(W,p,q,[sorted(u) for u in U],[sorted(v) for v in V],len(M),len(R),sorted(M-R)[:2],'U conn',connected(W,U))
