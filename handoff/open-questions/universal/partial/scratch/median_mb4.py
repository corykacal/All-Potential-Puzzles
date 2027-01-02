import sys,random,time
sys.path.insert(0,'lab')
from median_bars import *
r=random.Random(7)
T=3
best=[]
t=time.time()
def count(L,s,g):
    # number of monotone shortest plays, decisions
    from functools import lru_cache
    sys.setrecursionlimit(10000)
    memo={}
    def f(p):
        if p==g: return 1
        if p in memo: return memo[p]
        memo[p]=sum(f(q) for q in steps(p,L) if sum(abs(a-b) for a,b in zip(q,g))<sum(abs(a-b) for a,b in zip(p,g)))
        return memo[p]
    return f(s)
seen=0
while time.time()-t<240:
    con=[]
    for i in (0,1):
        for k in (2,3):
            for _ in range(r.choice((1,2,2,3))):
                s,u=r.choice('<>'),r.choice('<>')
                a=r.randint(1,T);b=r.randint(1,T)
                con.append((i,s,a,k,u,b))
    P=poses([T]*4,con)
    if not 20<=len(P)<=90: continue
    L=set(P)
    # connected
    q=[P[0]];S={P[0]}
    while q:
        for x in steps(q.pop(),L):
            if x not in S:S.add(x);q.append(x)
    if len(S)!=len(L): continue
    # extremes
    mx=0;pair=None
    for p in P:
        for g in P:
            d=sum(abs(a-b) for a,b in zip(p,g))
            if d>mx: mx,pair=d,(p,g)
    if mx<11: continue
    c=count(L,*pair)
    wrong=sum(len(list(steps(p,L))) for p in P)/len(P)
    score=(mx,-c,len(P))
    best.append((score,wrong,pair,sorted(set(con))));best.sort(reverse=True,key=lambda z:z[0]);best=best[:12];seen+=1
print(seen)
for b in best: print(b)
