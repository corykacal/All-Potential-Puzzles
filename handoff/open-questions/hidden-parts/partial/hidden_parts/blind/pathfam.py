# one step pair at the end of a path graph of swaps: e: n-1 -> 0?  general: search all boxes made of two involutions a,b (path) + one step pair c: x->y
import itertools,sys
from fam import reset,comp
for n in range(4,14):
    # path 0-1-2-...-n-1 with alternate swaps
    a=list(range(n));b=list(range(n))
    for i in range(0,n-1,2): a[i],a[i+1]=i+1,i
    for i in range(1,n-1,2): b[i],b[i+1]=i+1,i
    best=None
    for x in range(n):
        for y in range(n):
            if x!=y:
                f,g=comp(n,{x:y}); r=reset(n,[a,b,f,g])
                if r[0] and (best is None or r>best[0]): best=(r,x,y)
    print(n,best,(n*n-3)/2,flush=True)
