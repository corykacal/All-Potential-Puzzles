# choose certificates with small local addresses
from coord import *
from itertools import combinations
def allq8(p,x,z,T):
    d=hits(p,x,z,T)
    tr0=[g for g in d if (g[0]+g[3])%p==0 and neg(g,p) in d]
    S=set(tr0); best=None
    for g in tr0:
        for h in tr0:
            if g>=h: continue
            if (2*g[0]*h[0]+g[1]*h[2]+g[2]*h[1])%p: continue
            k=mulm(g,h,p)
            if k in S:
                m=max(d[q] for q in (g,h,k,neg(g,p),neg(h,p),neg(k,p)))
                if best is None or m<best[0]: best=(m,g,h,k,[d[q] for q in (g,h,k,neg(g,p),neg(h,p),neg(k,p))])
    return best
import sys
p,T=int(sys.argv[1]),int(sys.argv[2])
out=[]
for x,z,pn,pm,t in coords(p):
    if t!=T: continue
    b=allq8(p,x,z,T)
    if b: out.append((b[0],x,z,pn,pm,b[1:]))
out.sort()
for o in out[:4]: print(o)
print(len(out))
