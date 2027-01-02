"""corner contacts"""
from pr import *
import random,time
random.seed(3)
med=lambda a,b,c:tuple(sorted(t)[1] for t in zip(a,b,c))
def nb(P,v): return [w for i in range(len(v)) for e in(-1,1) for w in(v[:i]+(v[i]+e,)+v[i+1:],) if w in P]
def dists(P,s):
    d={s:0};q=[s]
    for x in q:
        for y in nb(P,x):
            if y not in d:d[y]=d[x]+1;q.append(y)
    return d
def steps(P):
    def f(v):
        for i in range(len(v)):
            for e in(-1,1):
                w=v[:i]+(v[i]+e,)+v[i+1:]
                if w in P: yield i,w
    return f
def test(P):
    P=set(P)
    for s in P:
        d=dists(P,s)
        for t,x in d.items():
            assert x==sum(abs(a-b) for a,b in zip(s,t))
            for y in nb(P,s):
                if sum(abs(a-b) for a,b in zip(y,t))<x: assert dists(P,y)[t]==x-1 if len(P)<40 else True
    k,l,b=b1_by_comp(sorted(P),steps(P));assert not any(b)
    return k
def corners(k):
    for i,j in combinations(range(len(k)),2):
        for a in range(k[i]):
            for b in range(k[j]):
                for x in(-1,1):
                    for y in(-1,1): yield i,j,a,b,x,y
def hit(c,p): i,j,a,b,x,y=c;return (p[i]-a)*x>=0 and (p[j]-b)*y>=0
# all unions of corners on 3x3 and 2x4, by closure
for k in((3,3),(2,4),(2,2,2)):
    V=list(product(*map(range,k)));cs=[frozenset(p for p in V if not hit(c,p)) for c in corners(k)]
    S={frozenset(V)};fr=S
    while fr: fr={s&c for s in fr for c in cs}-S;S=S|fr
    dis=0
    for P in S:
        if P: dis+=test(P)>1
    print(k,'machines',len(S),'disconnected',dis)
T=time.time();c=0
while time.time()-T<40:
    k=tuple(random.randint(1,5) for _ in range(random.randint(1,5)))
    V=list(product(*map(range,k)))
    if len(V)>300: continue
    cs=list(corners(k));cs=random.sample(cs,min(len(cs),random.randint(0,7)));P=[p for p in V if not any(hit(x,p) for x in cs)]
    if P: test(P);c+=1
print('random corner machines',c)
# converse: sets closed under medians
for k in((3,),(3,3),(2,2,2),(2,2,3),(2,2,2,2),(4,3)):
    V=list(product(*map(range,k)));cs=[c for c in corners(k)];con=bad=badd=0
    hs=[frozenset(p for p in V if hit(c,p)) for c in cs];ex=None
    for m in range(1,1<<len(V)):
        P={V[i] for i in range(len(V)) if m>>i&1}
        if len(k)==2 and len(V)==12 and random.random()>.25: continue
        if any(med(a,b,c) not in P for a,b,c in combinations(P,3)): continue
        rngs=[{p[i] for p in P} for i in range(len(k))]
        cut=set(V)
        for h in hs:
            if not h&P: cut-=h
        # single-bar limits at the ends of the used range
        cut={p for p in cut if all(min(r)<=x<=max(r) for x,r in zip(p,rngs))}
        conn=comps(P,lambda v:nb(P,v))[0]==1;con+=conn
        if cut!=P:
            if conn: bad+=1
            else:
                badd+=1
                if ex is None or len(P)<len(ex): ex=sorted(P)
    print(k,'joined median sets',con,'not cut by corners',bad,'| not joined and not cut by corners',badd,ex)
