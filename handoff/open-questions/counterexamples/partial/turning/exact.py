# independent check of the tilted pose with exact fractions: M=N=2, gap 1/10. Cells are convex polygons in the x,y plane, one z layer at a time.
from fractions import Fraction as Q
import sys; sys.path.insert(0,'handoff/open-questions/counterexamples/partial/turning')
from geo import PR
g=Q(1,10); t=g/2
b=PR(2,[[(0,True),(1,True)],[(1,False),(0,False)]])
def trimmed(C):
    """trimmed solid as pieces: every block of at most 2x2x2 cells of the solid, trimmed"""
    import itertools
    out=set()
    for c in C:
        for d in itertools.product((0,1),repeat=3):
            if all((c[0]+a,c[1]+e,c[2]+f) in C for a in range(d[0]+1) for e in range(d[1]+1) for f in range(d[2]+1)):
                out.add((c,d))
    return [[(c[k]+t,c[k]+d[k]+1-t) for k in range(3)] for c,d in out]
def sat(P,R):
    for A in (P,R):
        for i in range(len(A)):
            (x0,y0),(x1,y1)=A[i],A[(i+1)%len(A)]; n=(y1-y0,x0-x1)
            p=[n[0]*x+n[1]*y for x,y in P]; r=[n[0]*x+n[1]*y for x,y in R]
            if max(p)<min(r) or max(r)<min(p): return True
    return False
def place(pieces,co,si,c,sh):
    out=[]
    for (x0,x1),(y0,y1),z in pieces:
        pts=[(x0,y0),(x1,y0),(x1,y1),(x0,y1)]
        out.append(([(c[0]+sh[0]+co*(x-c[0])-si*(y-c[1]),c[1]+sh[1]+si*(x-c[0])+co*(y-c[1])) for x,y in pts],(z[0]+sh[2],z[1]+sh[2])))
    return out
def free(A,B): return all(a[1][1]<b[1][0] or b[1][1]<a[1][0] or sat(a[0],b[0]) for a in A for b in B)
P=[trimmed(C) for C in b.parts()]; W=place(trimmed(b.outside()),1,0,(0,0),(0,0,0))
# rational rotation by about -0.0578: tan(half)=-h
def rot(h): return (1-h*h)/(1+h*h),-2*h/(1+h*h)
e=Q(1,200); z0=(0,0,0)
def check(pa,pb,x0,x1,tilt,name):
    co,si=rot(tilt); S=[place(P[0],co,si,(Q(8),Q(3,2)),(0,pa,0)),place(P[1],1,0,(0,0),(0,pb,0)),
        place(P[2],1,0,(0,0),(x0,-g+e,0)),place(P[3],1,0,(0,0),(x1,g-e,0))]
    ok=all(free(s,W) for s in S) and all(free(S[i],S[j]) for i in range(4) for j in range(i))
    print(name,'strictly free' if ok else 'COLLISION'); return ok
if __name__=='__main__':
    h=Q(289,10000); m=Q(44,100)
    r=[check(m,1,1,1,h,'leaning, b=1, left rod at choice b'),check(m,1,0,1,h,'leaning, b=1, left rod at choice a'),
       check(m,Q(1,2),0,1,h,'leaning, b halfway'),check(m,0,0,1,h,'leaning, b=0'),check(m,0,0,0,h,'leaning, b=0, right rod at choice not b')]
    print(all(r))
    print('control, no lean, b halfway:'); check(Q(1,2),Q(1,2),0,1,Q(0),'flat plate a halfway')
