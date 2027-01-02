from math import gcd
from collections import deque
def moves(p,q,s):
    x,y=s; out=set()
    out|={(p,y),(0,y),(x,q),(x,0)}
    t=min(x,q-y); out.add((x-t,y+t))
    t=min(y,p-x); out.add((x+t,y-t))
    out.discard(s); return out
def test(p,q):
    N=p+q
    a=lambda T:(min(p,T),T-min(p,T)); b=lambda T:(T-min(q,T),min(q,T))
    path=[]
    for k in range(1,N):
        T=k*p%N; path+=[a(T),b(T)]
    L=len(path); assert L==2*(N-1)
    dist={(0,0):0}; Q=deque([(0,0)])
    while Q:
        s=Q.popleft()
        for t in moves(p,q,s):
            if t not in dist: dist[t]=dist[s]+1; Q.append(t)
    assert set(dist)==set(path)|{(0,0),(p,q)} and len(set(path))==L
    bd={(x,y) for x in range(p+1) for y in range(q+1) if x in(0,p) or y in(0,q)}
    assert set(dist)==bd
    corners={(0,0),(p,q),path[0],path[-1]}
    for i,s in enumerate(path):
        assert dist[s]==min(i+1,L-i)
        M=moves(p,q,s)
        nb={path[j] for j in(i-1,i+1) if 0<=j<L}
        assert nb<=M
        assert all(s in moves(p,q,t) for t in nb)
        for t in M-nb: assert t in corners
        for t in M:
            if t not in nb and s in moves(p,q,t): assert i in(0,L-1) and t in((0,0),(p,q)),(p,q,s,t)
    for d in range(1,q):
        k=next(k for k in range(1,N) if k*p%N==d)
        best=min(v for (x,y),v in dist.items() if y==d)
        assert best==2*min(k,N-1-k),(p,q,d)
for p in range(1,14):
    for q in range(1,14):
        if gcd(p,q)==1: test(p,q)
print("ok")
