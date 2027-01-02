from math import comb
from itertools import product
def tables(rows,cols):
    # count contingency tables rows x cols
    from functools import lru_cache
    cols=tuple(cols)
    @lru_cache(None)
    def f(i,rem):
        if i==len(rows): return int(not any(rem))
        tot=0
        def rec(j,left,cur):
            nonlocal tot
            if j==len(rem)-1:
                if left<=rem[j]:
                    tot+=f(i+1,tuple(sorted(cur+[rem[j]-left])))
                return
            for x in range(min(left,rem[j])+1): rec(j+1,left-x,cur+[rem[j]-x])
        rec(0,rows[i],[])
        return tot
    return f(0,tuple(sorted(cols)))
for n in (3,4,5,6,7):
    W=comb(n,n//2)
    if n<=3: print(n); continue
    if n<=5:
        a=comb(n,1); print(n,sum(1 for k in range(a+1) if 2*a-k<=W)); continue
    r1,r2=n,comb(n,2)
    M=[]
    for a in range(r1+1):
        t=(a,r1-a,r2-a,W-r1-r2+a)
        if min(t)>=0: M.append(t)
    tot=0
    for i,x in enumerate(M):
        for y in M: tot+=tables(x,y)
    print(n,len(M),tot)
