# triangle peg solitaire with r rows: ladder type of each start hole, goal one peg (anywhere / in start hole)
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
def mex(mask):
    k=0
    while mask>>k&1: k+=1
    return k
def run(r):
    idx={}
    for i in range(r):
        for j in range(i+1): idx[i,j]=len(idx)
    N=len(idx); J=[]
    for (i,j) in idx:
        for d,e in((0,1),(0,-1),(1,0),(-1,0),(1,1),(-1,-1)):
            a,b=(i+d,j+e),(i+2*d,j+2*e)
            if a in idx and b in idx: J.append((1<<idx[i,j]|1<<idx[a],1<<idx[b]))
    full=(1<<N)-1
    for goalkind in("any","same"):
        seen=set()
        for h in range(N):
            goal=(lambda s:s&(s-1)==0) if goalkind=="any" else (lambda s:s==1<<h)
            @lru_cache(None)
            def mask(s):
                if goal(s): return 1
                m=0
                for f,t in J:
                    if s&f==f and not s&t: m|=mask(s^f^t)
                return m|1<<(1+mex(m))
            s=full^(1<<h)
            def top(s):
                if goal(s): return 0
                m=0
                for f,t in J:
                    if s&f==f and not s&t: m|=mask(s^f^t)
                return 1+mex(m)
            print(r,goalkind,"hole",h,"type",top(s),"positions",mask.cache_info().currsize,"types seen",bin(mask(s)).count("1"), max(i for i in range(200) if mask(s)>>i&1))
for r in(4,5): run(r)
