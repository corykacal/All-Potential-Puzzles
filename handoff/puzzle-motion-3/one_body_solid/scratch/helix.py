from vis import cubes,closure,invisible,wind
from hull import test,homology,cdim,cbd
import sys
def line(path,q):
    """extend lattice path to q along the axes, in the order x, y, z"""
    p=list(path[-1])
    for ax in range(3):
        while p[ax]!=q[ax]:
            p[ax]+=1 if q[ax]>p[ax] else -1
            path.append(tuple(p))
def helix(n):
    c=[(0,0),(1,0),(1,1),(0,1)]
    path=[(0,0,0)]
    for k in range(4*n):
        a=c[k%4]; b=c[(k+1)%4]
        line(path,a+(k,)); line(path,b+(k,))
    top=4*n-1
    for q in ((0,-1,top),(-1,-1,top),(-1,-1,0),(-1,0,0)): line(path,q)
    return path
for n in (1,2,3):
    P=helix(n); assert len(P)==len(set(P))
    cs=cubes(P)
    lo=[min(c[i] for c in cs) for i in range(3)];hi=[max(c[i] for c in cs)+1 for i in range(3)]
    b=invisible(cs,lo,hi)
    print(n,len(P),wind(P),lo,hi,len(b),b[:10],test(P)[0])
