import sys,time
from findm import *
op=[((0,1),(0,2),(0,3),(1,0),(1,2),(2,1),(2,3),(3,0)),((0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,0),(2,3),(3,1)),((0,1),(0,2),(1,0),(1,2),(2,0),(2,3),(3,1),(3,2)),((0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(2,3),(3,0),(3,1)),((0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(2,3),(3,1),(3,2)),((0,1),(0,2),(0,3),(1,0),(1,2),(2,1),(2,3),(3,1),(3,2))]
for E in op:
    Z={p:{v for u,v in E if u==p} for p in range(4)}
    two=sorted(e for e in E if e[::-1] in E and e[0]<e[1]); one=sorted(e for e in E if e[::-1] not in E)
    for kind in ('free','BR2'):
        for n in (6,7):
            t=time.time(); r,it=find(Z,kind,n,True,25 if kind=='free' else 15)
            print('two-way',two,'one-way',one,kind,n,r if r in(None,'time') else 'FOUND',it,round(time.time()-t,1),flush=True)
            if r not in(None,'time'): break
