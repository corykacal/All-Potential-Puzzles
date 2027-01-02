"""The unique lowest pose of a face below total bend pi against a grid (200 random faces), and a count of local minima and saddles on a grid for 60 triples. One triple near pi showed no minimum because the lowest pose was closer to a corner than the grid step."""
from math import *
import itertools, random
def drop(L,u): return sum(l*(1-cos(t)) for l,t in zip(L,u))
def crit(L,b):
    "unique critical pose of the face, b<pi"
    k=min(range(len(L)),key=lambda i:L[i]); s=L[k]
    top=sum(asin(min(1,s/l)) for l in L)
    past=b>top
    def tot(h):
        r=sum(asin(h/l) for i,l in enumerate(L) if i!=k); a=asin(h/s)
        return r+(pi-a if past else a)
    lo,hi=0.0,s
    for _ in range(200):
        h=(lo+hi)/2
        if (tot(h)>b)==past: lo=h
        else: hi=h
    h=(lo+hi)/2
    u=[asin(min(1,h/l)) for l in L]
    if past:u[k]=pi-u[k]
    return u,h
rng=random.Random(5)
# critical point count by scanning: random starts of projected gradient, min value vs grid
worst=0
for _ in range(200):
    n=rng.choice([2,3]); L=[rng.uniform(.05,1) for _ in range(n)]; b=rng.uniform(.2,pi-1e-3)
    u,h=crit(L,b)
    assert abs(sum(u)-b)<1e-6,(L,b,u)
    N=300 if n==2 else 80
    if n==2: g=min(drop(L,(b*i/N,b-b*i/N)) for i in range(N+1))
    else: g=min(drop(L,(b*i/N,b*j/N,b*(N-i-j)/N)) for i in range(N+1) for j in range(N+1-i))
    assert drop(L,u)<=g+1e-9 and g-drop(L,u)<2e-3,(L,b,g,drop(L,u))
print("unique min ok")
# strict-local-extrema count on grid for 3 links
bad=0
for _ in range(60):
    L=[rng.uniform(.05,1) for _ in range(3)]; b=rng.uniform(1.5,3.1); N=60
    f={(i,j):drop(L,(b*i/N,b*j/N,b*(N-i-j)/N)) for i in range(N+1) for j in range(N+1-i)}
    nb=[(1,0),(0,1),(-1,0),(0,-1),(1,-1),(-1,1)]
    saddles=mins=0
    for (i,j),v in f.items():
        if i and j and N-i-j:
            ring=[f[i+a,j+c] for a,c in [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]]
            sg=[x>v for x in ring]; ch=sum(sg[q]!=sg[q-1] for q in range(6))
            if all(sg):mins+=1
            if ch>2:saddles+=1
    if mins!=1 or saddles: bad+=1;print(L,b,mins,saddles)
print("bad",bad)
