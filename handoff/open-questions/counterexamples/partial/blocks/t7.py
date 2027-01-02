import sys,time
from findm import *
k=int(sys.argv[1]); kind=sys.argv[2]; n=int(sys.argv[3]); lim=float(sys.argv[4])
exec(open('handoff/open-questions/counterexamples/partial/blocks/t6.py').read().split('for E in op')[0].split('import *')[1])
E=op[k]; Z={p:{v for u,v in E if u==p} for p in range(4)}
t=time.time(); r,it=find(Z,kind,n,True,lim)
print(k,kind,n,r if r in(None,'time') else 'FOUND %s'%(r[1],),it,round(time.time()-t,1),flush=True)
