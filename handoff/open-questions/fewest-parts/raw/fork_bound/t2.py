from core import *
for l in sorted(open(sys.argv[1]))[:int(sys.argv[2])]:
    h,p,e=l.split(':'); n=int(h.split()[2]); perm=list(map(int,p.split()))
    P=[[False]*n for _ in range(n)]
    for t in e.split():
        a,b=map(int,t.split('-'));P[a][b]=True
    check_ip(n,P,[[i<j and perm[i]<perm[j] for j in range(n)] for i in range(n)])
    r=[bool(solve(n,P,k,m)) for k,m in ((2,'dim'),(3,'dim'),(2,'good'))]
    t=time.time(); r.append(bool(solve(n,P,3))); print(h,len(e.split()),r,round(time.time()-t,2),flush=True)
