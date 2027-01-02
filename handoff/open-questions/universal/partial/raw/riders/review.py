# independent check of the statements of riding_pieces.md, written from its text only
import sys
sys.path.insert(0,'/root/work/riders/rp/lab')
from itertools import product
from collections import deque
def exact(k, sizes, legal):
    P=set(p for p in product(*[(0,1)]*k,*map(range,sizes)) if legal(p[:k],p[k:]))
    over={}
    for p in P: over.setdefault(p[:k],[]).append(p[k:])
    if set(over)!=set(s for s in product((0,1),repeat=k) if any(s)): return False,len(P)
    for s,h in over.items():
        H=set(h); q=[h[0]]; seen={h[0]}
        while q:
            a=q.pop()
            for i in range(len(a)):
                for d in(-1,1):
                    b=a[:i]+(a[i]+d,)+a[i+1:]
                    if b in H and b not in seen: seen.add(b); q.append(b)
        if seen!=H: return False,len(P)
        for j in range(k):
            t=s[:j]+(1-s[j],)+s[j+1:]
            if t in over and not H&set(over[t]): return False,len(P)
    return True,len(P)
def team_machine(k, away=True):
    m=-(-2*k//5); n=k-m
    A=list(range((m+1)//2)); B=list(range((m+1)//2,m))
    num={}; tm={}
    for T,name in((A,0),(B,1)):
        for i,b in enumerate(T,1): num[b]=i; tm[b]=name
    size={0:len(A),1:len(B)}
    pl={}
    for b in range(m):
        i=num[b]; N=size[tm[b]]
        pl[b]=(['P'] if m+i<=n else [])+['E']+(['S'] if i>=3 else [])+(['L'] if i>=2 else [])+(['R'] if i<N else [])+['N']
    def legal(s,h):
        x=[pl[b][h[b]] for b in range(m)]
        car=s[n:]   # carrier of b is switch n+b
        for b in range(m):
            if away and car[b]: continue
            if x[b]=='N' and not s[b] and not(not away and car[b]): return False
            if x[b]=='P' and not s[m+num[b]-1]: return False
        for a in range(m):
            for b in range(m):
                if a==b or (away and (car[a] or car[b])): continue
                if tm[a]!=tm[b] and x[a]==x[b]=='E': return False
                if tm[a]==tm[b] and x[a]=='R' and ((num[b]==num[a]+1 and x[b]=='L') or (num[b]==num[a]+2 and x[b]=='S')): return False
        return True
    return exact(k,[len(pl[b]) for b in range(m)],legal),[len(pl[b]) for b in range(m)]
for k in range(4,10):
    print('teams',k,team_machine(k), team_machine(k,False)[0], flush=True)
for k in range(3,7):
    print('hands',k,exact(k,[2,k,k],lambda s,h: s[h[1+h[0]]]))
M=((1,1,1),(2,4,3),(2,2,3))
print('map4',exact(4,[3,3],lambda s,h:s[M[h[0]][h[1]]-1]),'map5',exact(5,[3,3],lambda s,h:s[4] or s[M[h[0]][h[1]]-1]))
three=lambda s,h: s[1] or s[0 if h[0]==0 else 2]
print('three',exact(3,[2],three))
# flag example
def sq(p,mv):
    from itertools import combinations
    import itertools
    res={}
    for r in range(len(mv)+1):
        for c in combinations(mv,r):
            q=list(p)
            for i in c: q[i]^=1
            res[c]=bool(three(q[:3],q[3:]))
    return res
print('note example', sq((1,0,1,0),(2,3,0)))
print('my example', sq((1,1,1,1),(0,1,3)))
import riding_pieces as R
print('loops lift', R.betti(R.teams(5).poses()), 'no lift', R.betti(R.teams(5,lift=False).poses()))
for k in(3,4): print('hands comb',k,R.betti(R.hands(k,True).poses()), 'plain', R.betti(R.hands(k).poses()))
# five switches puzzle
A=(3,'E',1); B=(3,'E',2)
def leg(st):
    s,a,b=st[:5],A[st[5]],B[st[6]]
    if not any(s): return False
    if not s[3] and a!='E' and not s[a-1]: return False
    if not s[4] and b!='E' and not s[b-1]: return False
    return not(not s[3] and not s[4] and a==b=='E')
start=(0,1,0,0,0,1,2)
dist={start:0}; ways={start:1}; q=deque([start])
while q:
    u=q.popleft()
    nb=[u[:i]+(1-u[i],)+u[i+1:] for i in range(5)]+[u[:i]+(u[i]+d,)+u[i+1:] for i in(5,6) for d in(-1,1) if 0<=u[i]+d<3]
    for v in nb:
        if leg(v):
            if v not in dist: dist[v]=dist[u]+1; ways[v]=ways[u]; q.append(v)
            elif dist[v]==dist[u]+1: ways[v]+=ways[u]
goal=[v for v in dist if v[:5]==(1,0,0,0,0)]
d=min(dist[v] for v in goal); print('puzzle',d,sum(ways[v] for v in goal if dist[v]==d), leg(start))
