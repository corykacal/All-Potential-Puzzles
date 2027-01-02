import sys
from functools import lru_cache
def star(d,a,asym=None):
    cells=[(0,0)]+[(i,s*j) for i in range(d) for s in(1,-1) for j in range(1,(a if not asym else asym[2*i+(s<0)])+1)]
    idx={c:i for i,c in enumerate(cells)}
    mv=[]
    for i in range(d):
        for s in (1,-1):
            t=[]
            for c in cells:
                if c==(0,0): q=(i,s)
                elif c[0]==i: q=(i,c[1]+s); q=(0,0) if q[1]==0 else q
                else: q=c
                t.append(idx.get(q,idx[c]))
            mv.append(t)
    return cells,mv
def silent(mv,n):
    seen={(1<<n)-1}; cur=list(seen); k=0
    while cur:
        nx=[]
        for B in cur:
            if B&(B-1)==0: return k
            for t in mv:
                r=0;b=B
                while b: l=b&-b; r|=1<<t[l.bit_length()-1]; b^=l
                if r not in seen: seen.add(r); nx.append(r)
        cur=nx;k+=1
def click(mv,n):
    from functools import lru_cache
    sys.setrecursionlimit(10000)
    def split(B,t):
        r=[0,0];b=B
        while b: l=b&-b;i=l.bit_length()-1; r[t[i]!=i]|=1<<t[i]; b^=l
        return [x for x in r if x]
    memo={}
    def ok(B,k):
        if B&(B-1)==0: return True
        if k==0: return False
        lo,hi=memo.get(B,(0,10**9))
        if k>=hi: return True
        if k<=lo: return False
        for t in mv:
            if all(ok(x,k-1) for x in split(B,t)):
                memo[B]=(memo.get(B,(0,0))[0],k); return True
        memo[B]=(k,memo.get(B,(0,10**9))[1]); return False
    k=0
    while not ok((1<<n)-1,k): k+=1
    return k
if __name__=="__main__":
    for d,a in [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(4,1),(4,2)]:
        c,mv=star(d,a); print(d,a,len(c),"silent",silent(mv,len(c)),"click",click(mv,len(c)),flush=True)
