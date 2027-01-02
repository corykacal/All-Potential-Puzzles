import sys; from n5 import *
T=float(sys.argv[1]); total=int(sys.argv[2])
for s in sys.argv[3:]:
    t=time.time(); r,n,u=go(s.split('/'),T,1,total); print(s,n,u,round(time.time()-t,1),{k:v[:2] for k,v in r.items()},flush=True)
    for k,v in r.items():
        if k>=-3: print(v)
