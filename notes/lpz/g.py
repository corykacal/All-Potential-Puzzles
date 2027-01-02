# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# bit i may flip when all guard literals (offset d back, value v) hold; literals before bit 0 are dropped
from itertools import combinations, product
import math
def ecc(n,G):
    masks=[]
    for i in range(n):
        m=v=0
        for d,b in G:
            if i-d>=0: m|=1<<(i-d); v|=b<<(i-d)
        masks.append((1<<i,m,v))
    best=0
    def bfs(s):
        D={s:0}; F=[s]; k=0
        while F:
            H=[]
            for a in F:
                for b,m,v in masks:
                    if a&m==v:
                        c=a^b
                        if c not in D: D[c]=k+1; H.append(c)
            if H: k+=1
            last=F; F=H
        far=max(D,key=D.get); return D[far],far,len(D)
    d,f,c=bfs(0); d2,g,_=bfs(f)   # two sweeps, a lower bound of the diameter
    return max(d,d2),c
lits=[(d,b) for d in range(1,5) for b in (0,1)]
res=[]
for q in (1,2,3):
    for G in combinations(lits,q):
        if len({d for d,_ in G})<q: continue
        L=[ecc(n,G)[0] for n in (6,8,10,12)]
        r=(L[3]/max(L[1],1))**(1/4)
        res.append((math.log2(r)/(3+q),q,G,L,round(r,3)))
res.sort(reverse=True)
for x in res[:14]: print(round(x[0],4),*x[1:])
