import sys
from itertools import combinations
from functools import lru_cache
def layouts(n,k):
    seen=set()
    for c in combinations(range(1,n),k-1):
        m=(0,)+c; g=[b-a for a,b in zip(m,m[1:]+(n,))]
        r=g[::-1]
        can=min(min(tuple(g[i:]+g[:i]) for i in range(k)),min(tuple(r[i:]+r[:i]) for i in range(k)))
        if can not in seen: seen.add(can); yield can
def wins(n,g,B):
    pos=[0]
    for x in g[:-1]: pos.append(pos[-1]+x)
    m=set(pos)
    S=[(x,e) for x in range(n) for e in(1,-1)]
    ones=[sum(1<<i for i,(x,e) in enumerate(S) if (x+e*t)%n in m) for t in range(n)]
    @lru_cache(None)
    def f(l,r,at,mask,b):  # interval [-l,r]; at=1 right end, 0 left end; b budget left
        if mask&(mask-1)==0: return b>=(r if at else l)
        p=r if at else -l
        for side in(1,0):
            if l+r+1>=n: continue
            q=r+1 if side else -(l+1)
            c=abs(q-p)
            if b-c<abs(q): continue
            o=ones[q%n]; A=mask&o; Z=mask&~o
            nl,nr=(l,r+1) if side else (l+1,r)
            if (not A or f(nl,nr,side,A,b-c)) and (not Z or f(nl,nr,side,Z,b-c)): return True
        return False
    full=(1<<2*n)-1
    return all(not x or f(0,0,1,x,B) for x in(full&ones[0],full&~ones[0]))
if __name__=='__main__':
    for n in range(8,25):
        L=list(layouts(n,5)); h=-(-n//3)
        a=sum(wins(n,g,2*h-2) for g in L)
        b=[g for g in L if wins(n,g,2*h)] if (2*h<n and (n%3==0 or n<19)) else None
        msg='' if n<15 else ('' if a==0 and (b is None or b) else 'BAD')
        pred=2*((h-1)//2-1) if n%3==0 and n>=15 else None
        print(n,len(L),'below',a,'at',None if b is None else len(b),'predicted count',pred,msg,flush=True)
        if pred is not None and len(b)!=pred: print('COUNT',b)
    for k in(6,7,8):
        for n in range(k+4,19 if k<8 else 17):
            h=-(-n//(2*k//3))-2   # claimed impossible: n>floor(2k/3)(h+1)
            # largest h with n > m(h+1)
            m=2*k//3; h=(n-1)//m-1
            if h<1 or 2*h>=n: continue
            a=sum(wins(n,g,2*h) for g in layouts(n,k)); print(k,n,'budget',2*h,'winners',a,'BAD' if a else '',flush=True)
