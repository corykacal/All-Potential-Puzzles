# ladder types: type(goal)=0, type(p)=1+mex{types reachable}. Compute for acyclic puzzles and for products.
import sys, itertools
from functools import lru_cache
def mex(mask):
    k=0
    while mask>>k&1: k+=1
    return k
def succ(n): return range(n-1)  # t_n -> t_m iff m<=n-2
def op(m,n,goal):
    @lru_cache(None)
    def mask(a,b):
        if goal(a,b): return 1
        s=0
        for c in succ(a): s|=mask(c,b)
        for d in succ(b): s|=mask(a,d)
        return s|1<<(1+mex(s))
    def typ(a,b):
        if goal(a,b): return 0
        s=0
        for c in succ(a): s|=mask(c,b)
        for d in succ(b): s|=mask(a,d)
        return 1+mex(s)
    return typ(m,n)
for name,g in [("AND",lambda a,b:a==0 and b==0),("OR",lambda a,b:a==0 or b==0)]:
    print(name)
    for m in range(13): print("%3d:"%m," ".join("%3d"%op(m,n,g) for n in range(20)))
