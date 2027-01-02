# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# connected multigraphs without loops, m lines, n points, every point served: exact diameter
import sys,itertools
from collections import deque
def canon(n,E):
    best=None
    deg=[0]*n
    for a,b in E: deg[a]+=1; deg[b]+=1
    order=sorted(range(n),key=lambda v:-deg[v])
    groups=[]
    for v in order:
        if groups and deg[groups[-1][0]]==deg[v]: groups[-1].append(v)
        else: groups.append([v])
    for ps in itertools.product(*[itertools.permutations(g) for g in groups]):
        pos={}
        k=0
        for p in ps:
            for v in p: pos[v]=k; k+=1
        c=tuple(sorted(tuple(sorted((pos[a],pos[b]))) for a,b in E))
        if best is None or c<best: best=c
    return (n,best)
def grow(level,maxdeg):
    out=set()
    for n,E in level:
        deg=[0]*n
        for a,b in E: deg[a]+=1; deg[b]+=1
        for a in range(n):
            if deg[a]>=maxdeg: continue
            for b in range(a+1,n):
                if deg[b]<maxdeg: out.add(canon(n,E+((a,b),)))
            out.add(canon(n+1,E+((a,n),)))
    return out
def diam(n,E):
    m=len(E); 
    inc=[[] for _ in range(n)]
    for k,(a,b) in enumerate(E): inc[a].append((k,0)); inc[b].append((k,1))
    ok=bytearray(1<<m)
    need=[(sum(1<<k for k,b in I if b),sum(1<<k for k,b in I if not b)) for I in inc]
    full=(1<<m)-1
    good=[s for s in range(1<<m) if all((s&f) or ((~s)&full&z) for f,z in need)]
    for s in good: ok[s]=1
    best=0; arg=None
    for s in good:
        if s>full^s: continue
        d=bytearray(1<<m); q=[s]; d[s]=1; k=1; cnt=1
        while q:
            nx=[]
            for u in q:
                for i in range(m):
                    v=u^(1<<i)
                    if ok[v] and not d[v]: d[v]=1; nx.append(v); cnt+=1; last=(k,s,v)
            q=nx; k+=1
        assert cnt==len(good)
        if k-2>best: best=k-2; arg=(s,last[2])
    return best,len(good),arg
M=int(sys.argv[1]); maxdeg=int(sys.argv[2])
level={canon(2,((0,1),))}
for m in range(2,M+1):
    level=grow(level,maxdeg)
    top=(0,)
    c=0
    for n,E in level:
        if m>=n+1 and all(any(v in e for e in E) for v in range(n)):
            c+=1
            d=diam(n,E)
            if d[0]>top[0]: top=(d[0],d[1],n,E,d[2])
    print(m,len(level),c,top,flush=True)
