"""Check: home moves plus single exceptions on a two-coloured graph generate only loops of length 2^k."""
import itertools,random,time
from collections import deque
from puzzle_layers import loop_lengths
def graphs(n):
    E=list(itertools.combinations(range(n),2))
    for bits in range(1,1<<len(E)):
        e=[E[i] for i in range(len(E)) if bits>>i&1]
        yield e
def conn(n,e):
    adj=[[] for _ in range(n)]
    for a,b in e: adj[a].append(b);adj[b].append(a)
    s={0};q=[0]
    while q:
        x=q.pop()
        for y in adj[x]:
            if y not in s: s.add(y);q.append(y)
    return adj if len(s)==n else None
def bip(n,adj):
    col={0:0};q=[0]
    while q:
        x=q.pop()
        for y in adj[x]:
            if y not in col: col[y]=1-col[x];q.append(y)
            elif col[y]==col[x]: return False
    return True
def double(n,adj):
    return 2*n,[[y+n for y in adj[x]] for x in range(n)]+[[y for y in adj[x]] for x in range(n)]
def letters(n,adj,r,c,rng=None):
    lev={r:0,c:0};h={r:c,c:r};q=deque([r,c])
    while q:
        x=q.popleft()
        nb=list(adj[x]); 
        if rng: rng.shuffle(nb)
        for y in nb:
            if y not in lev: lev[y]=lev[x]+1;h[y]=x;q.append(y)
    H=[h[x] for x in range(n)]
    out={tuple(H)}
    for x in range(n):
        for y in adj[x]:
            L=list(H);L[x]=y;out.add(tuple(L))
    return sorted(out)
from collections import Counter
rng=random.Random(5)
res=Counter();t=time.time()
for n in (2,3,4):
    for e in graphs(n):
        adj=conn(n,e)
        if not adj: continue
        m,ad=(n,adj) if bip(n,adj) else double(n,adj)
        maps=letters(m,ad,0,ad[0][0])
        L=loop_lengths(maps,limit=150000)
        res[(n,None if L is None else tuple(sorted(L)))]+=1
    print(n,dict(res),time.time()-t,flush=True)
# without the double cover
res=Counter()
for n in (3,4,5):
    for e in (graphs(n) if n<5 else rng.sample(list(graphs(n)),60)):
        adj=conn(n,e)
        if not adj: continue
        maps=letters(n,adj,0,adj[0][0])
        L=loop_lengths(maps,limit=150000)
        res[(n,bip(n,adj),None if L is None else tuple(sorted(L)))]+=1
print(dict(res),time.time()-t)
