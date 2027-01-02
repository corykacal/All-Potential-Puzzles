from math import comb
from functools import lru_cache
import itertools
def parts(n,m=3):
    if n==0: yield ()
    for a in range(m,n+1):
        for r in parts(n-a,a): yield (a,)+r
def Fc(p,t):
    tot=0
    for l in p:
        v=[0]*l;v[0]=1
        for _ in range(t): v=[v[i-1]+v[(i+1)%l] for i in range(l)]
        tot+=l*v[0]
    return tot
for n in range(6,23,2):
    P=list(parts(n)); h=n//2; D=h if h%2 else h-1
    vec={p:[Fc(p,t) for t in range(1,n+1)] for p in P}
    a=b=0
    for p,q in itertools.combinations(P,2):
        d=next(i+1 for i in range(n) if vec[p][i]!=vec[q][i]); a=max(a,d)
        if sum(x%2 for x in p)!=sum(x%2 for x in q): b=max(b,d)
    assert (a,b)==(h,D),(n,a,b)
# adaptive probes, exact game on revealed successor structure (sizes only)
def game(n,obj):
    @lru_cache(None)
    def fin(paths): # possible multisets of cycle lengths completing the paths
        if not paths: return frozenset([()])
        a=paths[0];rest=paths[1:];o=set()
        if a>=3: o|={tuple(sorted(x+(a,))) for x in fin(rest)}
        for i in range(len(rest)):
            o|=fin(tuple(sorted(rest[:i]+rest[i+1:]+(a+rest[i],))))
        return frozenset(o)
    @lru_cache(None)
    def V(paths):
        f=fin(paths)
        if len(f)<=1 or (obj and len({sum(x%2 for x in p) for p in f})<=1): return 0
        b=99
        for i in range(len(paths)):
            if i and paths[i]==paths[i-1]: continue
            a=paths[i];rest=paths[:i]+paths[i+1:];w=0
            if a>=3 and fin(rest): w=max(w,V2(rest,a))
            for s in set(rest):
                r=list(rest);r.remove(s);q=tuple(sorted(r+[a+s]))
                if fin(q): w=max(w,V(q))
            b=min(b,1+w)
        return b
    def V2(rest,a): return V(rest)
    return V(tuple([1]*n))
print('ring',[(n,game(n,0),game(n,1)) for n in range(6,15,2)])
# preset n=6: n-2 probes never suffice, n-1 do
def preset(n,r,obj):
    good=[p for p in itertools.permutations(range(n))]
    def cyc(p):
        s=set();o=[]
        for i in range(n):
            if i not in s:
                k=0
                while i not in s:s.add(i);i=p[i];k+=1
                o.append(k)
        return tuple(sorted(o))
    L=[(p,cyc(p)) for p in good];L=[(p,c) for p,c in L if c[0]>=3]
    ans=False
    for s in range(r+1): # s successors, r-s predecessors; labels: succ 0..s-1, preds any r-s subset with overlap j
        for j in range(max(0,r-n),min(s,r-s)+1):
            pr=list(range(j))+list(range(s,s+r-s-j))
            if pr and pr[-1]>=n: continue
            d={};ok=True
            for p,c in L:
                k=tuple(p[i] for i in range(s))+tuple(p.index(i) for i in pr); v=sum(x%2 for x in c) if obj else c
                if d.setdefault(k,v)!=v: ok=False;break
            ans|=ok
    return ans
print('preset 6:',preset(6,4,0),preset(6,4,1),preset(6,5,0),preset(6,5,1))
# handoff
from collections import deque
SH={'A':(1,2,-3),'B':(1,-2,3),'C':(-1,2,4),'D':(-2,3,-4)}
def hand(off=()):
    def ok(s,r):
        on=lambda i:s>>(i-1)&1
        for k,c in SH.items():
            if k not in off and not any(on(abs(x))==(x>0) for x in c): return False
        if 'g2' not in off and ((r==1 and not on(2)) or (r==3 and on(2))): return False
        if 'g4' not in off and ((r in(1,3)) and on(4)): return False
        return True
    d={(0,0):0};c={(0,0):1};q=deque([(0,0)])
    while q:
        s,r=u=q.popleft()
        for v in [(s^(1<<i),r) for i in range(4)]+[(s,r+1),(s,r-1)]:
            if 0<=v[1]<=4 and ok(*v):
                if v not in d:d[v]=d[u]+1;c[v]=0;q.append(v)
                if d[v]==d[u]+1:c[v]+=c[u]
    return d.get((3,4)),c.get((3,4)),len(d)
print('handoff',hand(),hand('ABCD'),hand(('g2','g4')),hand(tuple('ABCD')+('g2','g4')),[hand((x,))[0] for x in('A','B','C','D','g2','g4')])
