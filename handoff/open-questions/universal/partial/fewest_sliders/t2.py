from one import *
import sys
tests={'two adj':(4,4,[(1,1),(2,2)]),'three diag':(7,7,[(1,1),(3,3),(5,5)]),'three perm':(7,7,[(1,3),(3,5),(5,1)])}
for name,(n,m,L) in tests.items():
    for T in(8,10,12,14):
        t=time.time(); r=one(n,m,grid(n,m,L),T,K=16); print(name,T,bool(r),round(time.time()-t,2),flush=True)
        if r: show(r); break
        t=time.time(); r=one(n,m,grid(n,m,L),T,att=False); print('  no att',T,bool(r),round(time.time()-t,2),flush=True)
