import itertools, random, math, numpy as np
from collections import deque,Counter
# crossbar
bad={(0,0):'02 14 20 23 24 30 34 42',(0,1):'00 03 22 23 24 31 43',(1,0):'03 04 11 21 22 23 31 42',(1,1):'00 01 10 12 13 23 31 41'}
bad={k:{(int(x[0]),int(x[1])) for x in v.split()} for k,v in bad.items()}
def states(b): return [s for s in itertools.product(range(5),repeat=4) if all((s[i],s[2+j]) not in b[i,j] for i in(0,1) for j in(0,1))]
def nbr(S,mode):
    S=set(S); N={s:[] for s in S}
    for s in S:
        if mode=='unit':
            for i in range(4):
                for d in(-1,1):
                    t=s[:i]+(s[i]+d,)+s[i+1:]
                    if t in S:N[s].append(t)
        if mode=='push':
            for i in range(4):
                for d in(-1,1):
                    x=s[i]+d
                    while (t:=s[:i]+(x,)+s[i+1:]) in S: N[s].append(t); x+=d
        if mode in('box1','box'):
            for t in S:
                if t!=s and (mode=='box' or all(abs(a-b)<=1 for a,b in zip(s,t))) and all(c in S for c in itertools.product(*[range(min(a,b),max(a,b)+1) for a,b in zip(s,t)])): N[s].append(t)
    return N
def bfs(N,s):
    d={s:0};c={s:1};q=deque([s])
    while q:
        u=q.popleft()
        for v in N[u]:
            if v not in d:d[v]=d[u]+1;c[v]=0;q.append(v)
            if d[v]==d[u]+1:c[v]+=c[u]
    return d,c
s,t=(1,4,3,0),(2,1,2,1)
for mode in('unit','box1','push','box'):
    S=states(bad);N=nbr(S,mode);d,c=bfs(N,s);mx=0;pr=[]
    for x in S:
        for y,z in bfs(N,x)[0].items():
            if z>mx:mx,pr=z,[]
            if z==mx:pr.append((x,y))
    dl=[bfs(nbr(states({**bad,k:set()}),mode),s)[0][t] for k in((0,0),(0,1),(1,0),(1,1))]
    print(mode,len(S),sum(map(len,N.values()))//2,d[t],c[t],'diam',mx,pr,dl)
# continuous travel by weighted grid: marks at integers and i+-alpha
import heapq
from fractions import Fraction as F
def cont(al,b):
    M=sorted({F(i) for i in range(5)}|{x for i in range(5) for x in(i-al,i+al) if 0<=x<=4}); ix={m:i for i,m in enumerate(M)}
    bd={k:{(i,j) for i in range(len(M)) for j in range(len(M)) if any(abs(M[i]-a)<al and abs(M[j]-c)<al for a,c in v)} for k,v in b.items()}
    ok=lambda s:all((s[i],s[2+j]) not in bd[i,j] for i in(0,1) for j in(0,1))
    S=tuple(ix[F(x)] for x in s);T=tuple(ix[F(x)] for x in t);D={S:F(0)};h=[(F(0),S)]
    mid=lambda p,q:(p+q)/2
    while h:
        d,u=heapq.heappop(h)
        if u==T:return d
        if d>D[u]:continue
        for i in range(4):
            for e in(-1,1):
                x=u[i]+e
                if 0<=x<len(M):
                    v=u[:i]+(x,)+u[i+1:]
                    if not ok(v):continue
                    m=mid(M[u[i]],M[x]) # open segment legality
                    leg=True
                    for o in((2,3) if i<2 else (0,1)):
                        for a,c in (b[i,o-2] if i<2 else b[o,i-2]):
                            p,q=(m,M[u[o]]) if i<2 else (M[u[o]],m)
                            if abs(p-a)<al and abs(q-c)<al:leg=False
                    if leg and d+abs(M[x]-M[u[i]])<D.get(v,1e9):D[v]=d+abs(M[x]-M[u[i]]);heapq.heappush(h,(D[v],v))
for al in(F(1,4),F(1,2),F(51,100),F(2,3),F(3,4),F(1)):
    print('alpha',al,cont(al,bad),6 if al<=F(1,2) else 8+70*al,[str(cont(al,{**bad,k:set()})) for k in bad] if al in(F(3,4),F(1,4)) else '')
# windows: one piece counts
def pieces(m):
    full=0;good=0
    idx=lambda i,j:i*m+j
    nb=[sum(1<<idx(a,b) for a in range(max(0,i-1),min(m,i+2)) for b in range(max(0,j-1),min(m,j+2))) for i in range(m) for j in range(m)]
    border=sum(1<<idx(i,j) for i in range(m) for j in range(m) if i in(0,m-1) or j in(0,m-1))
    for W in range(1<<(m*m)):
        f=W&border;r=f
        while f:
            g=0;k=f
            while k:
                l=k&-k;g|=nb[l.bit_length()-1];k^=l
            f=g&W&~r;r|=f
        good+=r==W
        if m==3 or m==2 or W%97==0:
            # loops of the legal complex: b1 = comps - chi
            L=~W&((1<<m*m)-1); c=[(i,j) for i in range(m) for j in range(m) if L>>idx(i,j)&1];C=set(c)
            e=sum((i+1,j) in C for i,j in c)+sum((i,j+1) in C for i,j in c);q=sum({(i+1,j),(i,j+1),(i+1,j+1)}<=C for i,j in c)
            seen=set();k=0
            for x in c:
                if x in seen:continue
                k+=1;st=[x];seen.add(x)
                while st:
                    i,j=st.pop()
                    for y in((i+1,j),(i-1,j),(i,j+1),(i,j-1)):
                        if y in C and y not in seen:seen.add(y);st.append(y)
            b1=k-(len(c)-e+q)
            # number of pieces not anchored
            rest=W&~r;p=1
            while rest:
                p+=1;f=rest&-rest;z=f
                while f:
                    g=0;kk=f
                    while kk:
                        l=kk&-kk;g|=nb[l.bit_length()-1];kk^=l
                    f=g&W&~z;z|=f
                rest&=~z
            assert p==1+b1,(m,W,p,b1)
    return good
print('windows',[pieces(m) for m in(2,3,4)])
# moment lemma
from scipy.optimize import minimize
rng=np.random.default_rng(0)
for N in range(2,12):
    k=N//2;l=N-k;CN=(math.sqrt(k)+math.sqrt(l))/math.sqrt(N);best=0
    f=lambda x:-np.mean(np.sqrt(1+((x-x.mean())/x.std())**2))
    for _ in range(60): best=max(best,-minimize(f,rng.normal(size=N)).fun)
    assert best<=CN+1e-9; print('N',N,round(CN,6),round(best,6),end='; ')
print()
# odd wins
def lg(k):return (k-1).bit_length()
from functools import lru_cache
@lru_cache(None)
def S(d,K):
    b=10**9
    if K==1:return 0
    if lg(K)<=d:b=lg(K)-1
    for k in range(2,int(K**.5)+1):
        if K%k==0 and lg(k)<d:b=min(b,lg(k)-1+S(d-lg(k),K//k))
    return b
for d in range(2,13):
    for h in range(1,d):
        b=min(h,d-h);q,r=divmod(h+b,b);c=(2**q-1)**(b-r)*(2**(q+1)-1)**r
        assert max(K for K in range(1,2**d+1,2) if S(d,K)<=h)==c,(d,h)
print('odd wins ok',[max(K for K in range(1,257,2) if S(8,K)<=h) for h in range(8)])
