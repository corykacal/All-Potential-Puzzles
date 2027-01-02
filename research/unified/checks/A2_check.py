"""Finite sanity checks for NOTE.md. Not proofs. Exact rational/integer arithmetic."""
import random, heapq, itertools, sys
from fractions import Fraction as Q

def reading_distance(nv, tris, g, pts):
    """min variation of the PL function g (distinct integer vertex values) between vertices pts:
    exact distance in the graph of level components (Reeb graph)."""
    vals=sorted(set(g)); levels=[]
    for a,b in zip(vals,vals[1:]): levels += [Q(a),Q(a+b,2)]
    levels.append(Q(vals[-1]))
    edges=sorted({tuple(sorted(e)) for t in tris for e in itertools.combinations(t,2)})
    comp={}; 
    def comps(t):
        par={}
        def f(x):
            while par[x]!=x: x=par[x]
            return x
        meet={}
        for e in edges:
            u,v=e
            if g[u]==t and g[v]==t: key=[('v',u),('v',v)]
            elif g[u]==t: key=[('v',u)]
            elif g[v]==t: key=[('v',v)]
            elif (g[u]-t)*(g[v]-t)<0: key=[('e',e)]
            else: key=[]
            meet[e]=key
            for k in key: par.setdefault(k,k)
            if len(key)==2: par[f(key[0])]=f(key[1])
        for T in tris:
            ks=[k for e in itertools.combinations(sorted(T),2) for k in meet[e]]
            for a,b in zip(ks,ks[1:]): par[f(a)]=f(b)
        return {k:f(k) for k in par}
    C=[comps(t) for t in levels]
    adj={}
    def link(a,b,w): adj.setdefault(a,{})[b]=w; adj.setdefault(b,{})[a]=w
    for i in range(len(levels)-1):
        w=levels[i+1]-levels[i]
        for e in edges:
            def at(j):
                t=levels[j]; u,v=e
                if min(g[u],g[v])<=t<=max(g[u],g[v]):
                    for k in (('e',e),('v',u),('v',v)):
                        if k in C[j] and (k[0]=='e' or g[k[1]]==t): return (j,C[j][k])
            a,b=at(i),at(i+1)
            if a and b: link(a,b,w)
    node={p:(levels.index(g[p]),C[levels.index(g[p])][('v',p)]) for p in pts}
    out={}
    for p in pts:
        D={node[p]:Q(0)}; h=[(Q(0),0,node[p])]; c=0
        while h:
            d,_,x=heapq.heappop(h)
            if d>D[x]: continue
            for y,w in adj.get(x,{}).items():
                if y not in D or d+w<D[y]:
                    D[y]=d+w; c+=1; heapq.heappush(h,(d+w,c,y))
        for q in pts: out[p,q]=D[node[q]]
    return out

def fourpoint(D,p,q,r,s):
    a=sorted([D[p,q]+D[r,s],D[p,r]+D[q,s],D[p,s]+D[q,r]]); return a[2]==a[1]

def grid(n,hole=False):
    idx=lambda i,j:i*(n+1)+j; T=[]
    for i in range(n):
        for j in range(n):
            if hole and i==n//2 and j==n//2: continue
            T+=[(idx(i,j),idx(i+1,j),idx(i+1,j+1)),(idx(i,j),idx(i,j+1),idx(i+1,j+1))]
    return (n+1)**2,T

def one_reading(trials=300):
    rnd=random.Random(1); n=5; N,T=grid(n); _,A=grid(n,True); bad=0
    for _ in range(trials):
        g=list(range(N)); rnd.shuffle(g)
        pts=rnd.sample(range(N),6)
        D=reading_distance(N,T,g,pts)
        assert all(fourpoint(D,*x) for x in itertools.combinations(pts,4))
        D=reading_distance(N,A,g,pts)
        bad+=not all(fourpoint(D,*x) for x in itertools.combinations(pts,4))
    print("disc: 4-point held in",trials,"random readings; annulus violations:",bad)
    # unfilled cycle: a ring of triangles with reading pulled back from the folded C4 violates 4PC
def collar(maxn=12):
    """cell with boundary n edges; readings (fold, depth). Dijkstra on grid paths incl. diagonals."""
    for n in range(1,maxn+1):
        m=4; L=n*m; f=[min(t%m,m-t%m)*Q(1,m) for t in range(L)]  # fold 0..1/2..0
        S=4; Nn=Q(n,4); dep=[Nn*s/S for s in range(S+1)]
        # everything at depth 1 and deeper is given travel zero among itself: worst case filling
        for src in range(L):
            D={(src,0):Q(0)}; h=[(Q(0),(src,0))]
            while h:
                d,(t,s)=heapq.heappop(h)
                if d>D[t,s]: continue
                nb=[((t+a)%L,s+b) for a in(-1,0,1) for b in(-1,0,1) if 0<=s+b<=S]
                if s==S: nb+=[(x,S) for x in range(L)]
                for y in nb:
                    w=abs(f[y[0]]-f[t])+abs(dep[y[1]]-dep[s]) if not(s==S and y[1]==S) else Q(0)
                    if d+w<D.get(y,10**9): D[y]=d+w; heapq.heappush(h,(d+w,y))
            for t in range(L):
                k=abs(t-src); assert D[t,0]==Q(min(k,L-k),m),(n,src,t,D[t,0])
    print("two readings: boundary metric exact for relation lengths 1 to",maxn)
def cycles(maxn=40):
    for n in range(4,maxn+1):
        d=lambda a,b:min((a-b)%n,(b-a)%n); h=n//2
        p,q,r,s=0,1,h,h+1
        assert d(p,r)+d(q,s)==2*h>max(d(p,q)+d(r,s),d(q,r)+d(s,p))
        assert sum(d(i,(i+1)%n) for i in range(n))==n
    for n in range(3,maxn+1): assert sum(1-(n-1) for i in range(n))!=0
    print("cycle inequalities 4 to",maxn)
one_reading(); collar(); cycles()
