import sys,time; sys.path.insert(0,'/home/user/work/lantern/final/attack/escape')
from pair import *
b=Board('/tmp/w_escape/stl/seed9_medium')
for phi in map(float,sys.argv[1:]):
    t=time.time(); N,S=necks(b,1,phi); print(phi,{k:(round(v,3),at.round(2) if at is not None else None) for k,(v,at) in N.items()},round(time.time()-t,1),flush=True)
    v,at=N['free']
    if at is not None:
        for c in contacts(S,at,v): print('   ',*c)
