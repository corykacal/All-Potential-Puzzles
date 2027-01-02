import sys
sys.path.insert(0,'../lab'); sys.path.insert(0,'.')
import hole_free as H
from collections import Counter
from try1 import strong,comps2,nb,squares
def core(P):
    P=set(P)
    while True:
        L=[p for p in P if sum(q in P for q in nb(p))<=1]
        if not L or len(P)==1: return P
        P-=set(L)
def topgraph(P):
    "vertices of degree>=3 of the core and the multigraph of paths between them"
    C=core(P); deg={p:[q for q in nb(p) if q in C] for p in C}
    V=[p for p in C if len(deg[p])>=3]; ix={p:i for i,p in enumerate(V)}; E=Counter()
    for p in V:
        for q in deg[p]:
            a,b=p,q
            while b not in ix:
                n=[r for r in deg[b] if r!=a][0]; a,b=b,n
            E[tuple(sorted((ix[p],ix[b])))]+=1
    return len(V),{k:v//2 for k,v in E.items()},C
for n in range(2,8):
    c=H.complete(n)
    assert all(strong(f) and comps2(f)==1 for f in c)
    P=H.positions(c); assert squares(P)==0
    print(n,[len(c[0]),len(c[0][0]),len(c[1][0])],len(P),topgraph(P)[:2] if n>=4 else len(core(P)))
H.show(H.complete(4))
