# Two true solids: a plate and a stool with three feet on a track with three arms. Exact fractions.
import random
from fractions import Fraction as Q
from itertools import combinations, product
import sys
sys.path.insert(0,'/home/user/swarm/planar_part_review/lab')
from three_rooms_check import HOME, PAGES, read
ALPHA=Q(3,4); T=10
ARMS=[[(0,0,0),(1,0,0),(2,0,0),(2,1,0),(1,1,0)],[(0,0,0),(-1,0,0),(-2,0,0),(-2,1,0),(-1,1,0)],[(0,0,0),(0,0,1),(0,0,2),(0,1,2),(0,1,1)]]
def bounds(home,pages):
    """For every point the lower and upper bound of each foot."""
    out={}
    for x in home:
        m=[p.get(x,'_') for p in pages]; v=lambda c:{'_':0,'o':2}.get(c,1)
        out[x]=((-v(m[1]),v(m[0])),(0 if home[x]=='.' else 1,1),(0,v(m[2])))
    return out
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def meet(A,B):
    """Do two open parallelepipeds (center, three half edges) overlap?"""
    gap=[b-a for a,b in zip(A[0],B[0])]; E=A[1]+B[1]
    for g,h in combinations(E,2):
        n=cross(g,h)
        if any(n) and abs(dot(n,gap))>=sum(abs(dot(n,e)) for e in E): return False
    return True
def turn(w):
    """Exact rotation with the horizontal vector 2 tan(angle/2) axis = w."""
    x,y=w; n=4+x*x+y*y                       # Cayley form
    return ((( 4+x*x-y*y)/n, 2*x*y/n, 4*y/n),(2*x*y/n,(4-x*x+y*y)/n,-4*x/n),(-4*y/n,4*x/n,(4-x*x-y*y)/n))
app=lambda U,v:tuple(dot(r,v) for r in U)
def pose(c,R):
    """Tilt and lift of the stool with feet over R(0,0), R(1,0), R(0,1) at heights c."""
    s,t,u=c; kx,ky=Q(t-s)/R,Q(u-s)/R
    return turn((ky,-kx)),(Q(0),Q(0),Q(s))
def box(x,y,lo,hi):
    h=ALPHA/2; return ((Q(x),Q(y),(Q(lo)+hi)/2),((h,Q(0),Q(0)),(Q(0),h,Q(0)),(Q(0),Q(0),(Q(hi)-lo)/2)))
def places(b,R,off):
    """Each place: origin, columns on the plate, pin on the stool."""
    O=[((0,0,0),0,'lo'),((off,0,0),0,'hi'),((R,0,0),1,'lo'),((0,R,0),2,'hi')]; out=[]
    low=(-2,0,0); high=(2,1,2)
    for o,f,side in O:
        cols=[]
        for (i,j),v in b.items():
            lo,hi=v[f]
            if side=='lo' and lo>low[f]: cols.append(box(-i,-j,-T,lo-1+ALPHA))
            if side=='hi' and hi<high[f]: cols.append(box(-i,-j,hi+1-ALPHA,T))
        out.append((o,cols,box(0,0,0,T) if side=='lo' else box(0,0,-T,0)))
    return out
def overlap(pl,X,c,R):
    U,q=pose(c,R)
    for o,cols,pin in pl:
        ctr=tuple(a+b for a,b in zip(o,pin[0])); m=tuple(a+b-d for a,b,d in zip(app(U,ctr),q,o))
        P=(m,tuple(app(U,e) for e in pin[1]))
        for C in cols:
            D=(tuple(a+b for a,b in zip(C[0],(X[0],X[1],0))),C[1])
            if abs(D[0][0]-P[0][0])<1 and abs(D[0][1]-P[0][1])<1 and meet(D,P): return True
    return False
def ideal(b,X,c,shift=Q(0)):
    """In a box of half width ALPHA+shift around a forbidden point? (foot heights c)"""
    A=ALPHA+shift
    for (i,j),v in b.items():
        if abs(X[0]-i)<A and abs(X[1]-j)<A:
            for f in range(3):
                lo,hi=v[f]
                if c[f]<lo-1+A or c[f]>hi+1-A: return True
    return False
if __name__=="__main__":
    home=read(HOME); pages=[read(p) for p in PAGES]; b=bounds(home,pages)
    R=10**6; pl=places(b,R,100); rng=random.Random(5); n=[0,0,0]
    eps=Q(1,10**4)
    for k in range(1500):
        arm=rng.choice(ARMS); e=rng.randrange(4); t=Q(rng.randint(0,16),16)
        c=tuple(p+(q-p)*t for p,q in zip(arm[e],arm[e+1]))
        if k%2:
            X=(Q(rng.randint(0,64),16),Q(rng.randint(0,64),16))
        else:
            w=arm[e]; good=[x for x,v in b.items() if all(l<=z<=h for z,(l,h) in zip(w,v))]
            x=rng.choice(good); X=tuple(min(Q(4),max(Q(0),v+Q(rng.randint(-4,4),16))) for v in x)
        small,big=ideal(b,X,c,-eps),ideal(b,X,c,eps)
        real=overlap(pl,X,c,R)
        if small==big:
            assert real==small,(X,c,real,small); n[real]+=1
        else: n[2]+=1
    print("legal, blocked, too close to tell:",n)
