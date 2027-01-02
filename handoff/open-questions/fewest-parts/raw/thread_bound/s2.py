from circ import *
import sys
D=int(sys.argv[1]); nrm=3
V=[v for v in vecs(2,D,nrm+1) if sum(l1(p) for p in v)==nrm]
print(len(V))
def ev(v): return tuple(sum(p) for p in v)
best=[]
for i,a in enumerate(V):
    ea=ev(a)
    for b in V[i:]:
        eb=ev(b)
        if not (all(x+y==0 for x,y in zip(ea,eb)) or all(x==y for x,y in zip(ea,eb))): continue
        det=padd(pmul(a[0],b[1]),pneg(pmul(a[1],b[0])))
        L=oddrate_num(det)
        if L>1e-6: best.append((L/4,L,a,b))
best.sort(reverse=True)
for x in best[:10]: print(x)
