from patch import patches
from sat import CASES,odd_torsion
from itertools import permutations
from collections import Counter
import sys
v=int(sys.argv[1])
for n,H in CASES.items():
    P=[[x for x in patches(H,5,v,c,11 if n=='P' else 9)] for c in range(3)]
    print(n,[Counter(len(t) for t,_ in p) for p in P])
    def images(p):
        out={}
        for t,u in p:
            for q in permutations(range(5,v)):
                m=list(range(5))+list(q)
                out[frozenset((min(m[a],m[b]),max(m[a],m[b])) for a,b in u)]=(len(t),[(m[a],m[b],m[c]) for a,b,c in t])
        return list(out.items())
    I=[images(p) for p in P]; print([len(i) for i in I]); hits=Counter(); ex={}
    for u0,(f0,t0) in [(u,(len(t),list(t))) for t,u in P[0]]:
        for u1,(f1,t1) in I[1]:
            if f0+f1>19 or u0&u1: continue
            for u2,(f2,t2) in I[2]:
                if f0+f1+f2<=27 and not u2&(u0|u1):
                    T=t0+t1+t2
                    k=(len({x for t in T for x in t}),f0,f1,f2,len({tuple(sorted(t)) for t in T})); hits[k]+=1; ex.setdefault(k,T)
    for k in hits: print(k,hits[k],odd_torsion(ex[k]),ex[k])
