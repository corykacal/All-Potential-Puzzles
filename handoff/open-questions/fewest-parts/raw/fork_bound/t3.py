from core import *
from collections import Counter
C=Counter()
for l in sorted(open(sys.argv[1]))[:int(sys.argv[2])]:
    h,p,e=l.split(':'); n=int(h.split()[2]); perm=list(map(int,p.split()))
    if len(perm)!=n: continue
    P=[[False]*n for _ in range(n)]
    for t in e.split():
        if '-' in t:
            a,b=map(int,t.split('-'));P[a][b]=True
    try: check_ip(n,P,[[i<j and perm[i]<perm[j] for j in range(n)] for i in range(n)])
    except AssertionError: continue
    fx=[list(range(n)),sorted(range(n),key=lambda i:perm[i])]
    r=(bool(solve(n,P,3,'dim',fix=fx)),bool(solve(n,P,3,fix=fx)))
    C[r]+=1
    if not r[1]: print(h)
print(C)
