"""Three long snakes on seven touching ring grooves. Gem comes out when no snake lies on the middle ring.
python3 -B solve.py            numbers for the four boards
A snake is a path of spots (the 24 cusps between rings). A pull: take one end, draw the snake along as far as you like."""
import math, sys, random
from collections import deque
sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
HEX=[(0,0),(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]      # middle ring first
POS=[]; RINGS=[]; EDGES=set()
for q,r in HEX:
    c=(3**.5*(q+r/2),1.5*r); v=[]
    for k in range(6):
        a=math.radians(60*k+30); p=(c[0]+math.cos(a),c[1]+math.sin(a))
        i=next((i for i,o in enumerate(POS) if math.dist(p,o)<.05),None)
        if i is None: POS.append(p); i=len(POS)-1
        v.append(i)
    RINGS.append(v); EDGES|={tuple(sorted((v[k],v[(k+1)%6]))) for k in range(6)}
MID=set(RINGS[0])
def graph(stones=()):
    adj={i:[] for i in range(24)}
    for a,b in EDGES-{tuple(sorted(s)) for s in stones}: adj[a].append(b); adj[b].append(a)
    return adj
def on_ring(p): return any(a in MID and b in MID for a,b in zip(p,p[1:]))
def won(s): return not any(map(on_ring,s))
canon=lambda p: min(p,p[::-1])
def pulls(adj,s):
    """every state one pull away: (snake, leading end's trail) -> state"""
    for i,p in enumerate(s):
        other={v for j,q in enumerate(s) if j!=i for v in q}
        for d in (p,p[::-1]):                       # d[-1] leads
            todo,seen=[(d,())],{d}
            while todo:
                q,tr=todo.pop()
                for w in adj[q[-1]]:
                    if w in other or w==q[-2] or w in q[1:]: continue
                    n=q[1:]+(w,)
                    if w==q[0] and len(q)<6 or n in seen: continue
                    seen.add(n); t=tr+(w,); todo.append((n,t))
                    yield (i,d[-1],t),s[:i]+(canon(n),)+s[i+1:]
def moves(adj):
    memo={}
    def f(s):
        if s not in memo:
            best={}
            for lab,t in pulls(adj,s):
                if t!=s and (t not in best or len(lab[2])<len(best[t][2])): best[t]=lab
            memo[s]=[(l,t) for t,l in best.items()]
        return memo[s]
    return f
def paths(adj,n):
    out=set()
    def go(p):
        if len(p)==n: out.add(canon(tuple(p))); return
        for w in adj[p[-1]]:
            if w not in p: go(p+[w])
    for v in adj: go([v])
    return sorted(out)
def region(f,start):
    d={start:0}; q=deque([start])
    while q:
        s=q.popleft()
        for _,t in f(s):
            if t not in d: d[t]=d[s]+1; q.append(t)
    return d
def to_goal(f,states):
    d={s:0 for s in states if won(s)}; q=deque(d)
    while q:
        s=q.popleft()
        for _,t in f(s):
            if t not in d: d[t]=d[s]+1; q.append(t)
    return d
def route(f,d,s):
    out=[]
    while d[s]: lab,s=min(((l,t) for l,t in f(s) if d[t]==d[s]-1),key=lambda x:len(x[0][2])); out.append((lab,s))
    return out
def careless(f,s0,tries=100,cap=3000,seed=1):
    r=random.Random(seed); res=[]
    for _ in range(tries):
        s=s0; last=None; n=0
        while not won(s) and n<cap:
            o=f(s); i=[x for x in o if x[0][0]!=last] or o      # does not move the same snake twice running
            l,s=r.choice(i); last=l[0]; n+=1
        res.append(n)
    res.sort(); return res[len(res)//2],sum(x<cap for x in res)/tries
