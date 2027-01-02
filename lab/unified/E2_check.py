"""Checks for NOTE.md. python3 E2_check.py"""
import sys, math, heapq, random
from fractions import Fraction as Q
sys.path.insert(0,__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..'))
from lane_plate import compile_tracks, inside, sub, cross, dot

# ---------- 1. free_plate: the special rod, exact rationals ----------
def raydist_gt(c,e,seg,r):
    """ray c+te (t>=0) has sup distance >= r from seg, i.e. misses open cube sum. exact LP in (t,s) by vertex clipping"""
    a,b=seg; d=sub(b,a)
    # constraints -r < c+te-a-s d < r, 0<=s<=1, t in [0,T]: clip polygon
    T=Q(200); P=[(Q(0),Q(0)),(T,Q(0)),(T,Q(1)),(Q(0),Q(1))]
    for k in range(3):
        for sg in (1,-1):
            f=lambda p:r-sg*(c[k]+p[0]*e[k]-a[k]-p[1]*d[k])
            N=[]
            for p,q in zip(P,P[1:]+P[:1]):
                fp,fq=f(p),f(q)
                if fp>=0:N.append(p)
                if fp*fq<0:
                    l=fp/(fp-fq);N.append((p[0]+l*(q[0]-p[0]),p[1]+l*(q[1]-p[1])))
            P=N
            if not P:return True
    # closed intersection nonempty: open one nonempty iff the barycentre is strict in all
    g=(sum(p[0] for p in P)/len(P),sum(p[1] for p in P)/len(P))
    return not all(abs(c[k]+g[0]*e[k]-a[k]-g[1]*d[k])<r for k in range(3))
def loop(i,n,m,h):
    y0=Q(6*(n+1));w=24*m*h
    p=[(Q(0),y0-w,Q(4*i)),(Q(0),y0-w,4*i-2*w),(Q(0),y0+w,4*i-2*w),(Q(0),y0+w,Q(4*i))]
    return list(zip(p,p[1:]))
random.seed(1); tot=0
for n,rows in [(1,((1,),)),(2,((2,1),)),(3,((2,3,1),(None,None,3))),(3,((2,None,1),))]:
    tr=compile_tracks(rows,n); m=len(tr); de=Q(1,8); h=de/(384*m)
    for i in range(1,n+1):
        c=(-84*m*h,Q(6*(n+1)),4*i-192*m*h); e=(Q(1,2),Q(0),Q(1))
        assert all((x/h).denominator==1 for x in c)
        assert not any(inside(s,c,de/2) for s in tr)           # retained centre
        assert all(raydist_gt(c,e,s,8*m*h) for s in tr)         # needs only 4h
        for j in range(1,n+1): assert all(raydist_gt(c,e,s,8*m*h) for s in loop(j,n,m,h))
    # ordinary centres near the loop: a direction missing T and every loop by 4h
    L=[s for j in range(1,n+1) for s in loop(j,n,m,h)]
    for _ in range(40):
        i=random.randint(1,n); A=192*m
        a=random.randint(-A,A); s=random.choice([A,-A]); xz=random.choice([(a,s),(s,a)])
        c=(xz[0]*h,6*(n+1)+random.randint(-A//2,A//2)*h,4*i+xz[1]*h)
        if any(inside(q,c,de/2) for q in tr): continue
        for _ in range(500):
            e=(Q(random.randint(-64,64),64),Q(random.randint(-64,64),64),Q(1))
            if all(raydist_gt(c,e,q,4*h) for q in list(tr)+L): break
        else: raise AssertionError
        tot+=1
print("1 ok: special rods miss tracks and loops by 8mh; ordinary centres rerouted:",tot)

# ---------- 2. puck: cover Dijkstra and the comb ----------
def legal(x,y,t,tol=1e-9): return 10*(abs(math.cos(t))+abs(math.sin(t)))+max(abs(x),abs(y))<=13+tol and x*x+y*y>=4-tol
step=.25; th=[k*.04 for k in range(-4,5)]; N=12
def nb(s):
    i,j,k,w=s
    for a,b,c in((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
        I,J,K=i+a,j+b,k+c
        if 0<=K<9 and legal(I*step,J*step,th[K]):
            W=w
            if a and I+i in(1,-1) and False: pass
            # cut: signed crossings of {x=0-}, above +1, below -1 (clockwise count of strips)
            if a and min(i,I)==-1: W+= a if j>0 else -a
            if abs(W)<=8: yield (I,J,K,W),abs(a)*step
s0=(-10,0,4,0);D={s0:0};H=[(0,s0)]
while H:
    d,s=heapq.heappop(H)
    if d>D[s]:continue
    for t,c in nb(s):
        if d+c<D.get(t,1e9):D[t]=d+c;heapq.heappush(H,(d+c,t))
res={j:(D[((10 if j%2 else -10),0,4,j)]) for j in range(0,8)}
print("2 puck least raw x by number of half turns:",res)
assert all(abs(res[j]-(4*j+1 if j else 0))<1e-9 for j in res)
assert all(abs(D[((10 if j%2 else -10),0,4,-j)]-(4*j+1))<1e-9 for j in range(1,8))
nom=lambda b:sum(2 for j in range(1,400,2) if 5*j<=b); tru=lambda b:sum(2 for j in range(1,400,2) if 4*j+1<=b)
good=[b/10 for b in range(0,1500) if nom(b/10)==tru(b/10)]
runs=[];
for b in good:
    if runs and abs(runs[-1][1]+.1-b)<1e-6:runs[-1][1]=b
    else:runs.append([b,b])
print("  nominal counts agree for b in (grid .1):",runs)
for _ in range(20000):   # comb in the top strip, outgoing from the left
    x=random.uniform(-2,2); y=random.uniform(math.sqrt(4-x*x),3); f=min(1,x+2); yy=y+f*(3-y)
    V=[(-2.5,0),(-2,yy),(x,yy),(x,y)]
    for p,q in zip(V,V[1:]):
        assert q[0]>=p[0]-1e-12
        for k in range(21): assert legal(p[0]+k/20*(q[0]-p[0]),p[1]+k/20*(q[1]-p[1]),0)
# ---------- 3. fin ----------
def leg3(x,y,t):
    w=10*(abs(math.cos(t))+abs(math.sin(t)))
    if w+abs(x)>11+1e-12 or w+abs(y)>13+1e-12: return False
    px,py=x-5*math.cos(t),y-5*math.sin(t); X=-5.09
    return math.hypot(max(px-X,0),max(abs(py)-.1,0))>=.1-1e-12
def comps(x):
    Y=[-2+.02*k for k in range(201)];T=[-.1+.002*k for k in range(101)]
    G={(a,b) for a in range(201) for b in range(101) if leg3(x,Y[a],T[b])}
    # bounded complementary components inside the rectangle = holes
    bad={(a,b) for a in range(201) for b in range(101)}-G; holes=0
    while bad:
        st=[bad.pop()];edge=False
        while st:
            a,b=st.pop(); edge|=a in(0,200) or b in(0,100)
            for da in(-1,0,1):
                for db in(-1,0,1):
                    q=(a+da,b+db)
                    if q in bad:bad.remove(q);st.append(q)
        holes+=not edge
    return holes
print("3 fin: holes of the level x:",{x:comps(x) for x in(0,.004,.008,.0099,.01,.02)})
for t in [k*.001 for k in range(-80,81)]:
    assert leg3(0,1,t) and leg3(0,-1,t)
for y in [k*.01 for k in range(-100,101)]: assert leg3(0,y,.08) and leg3(0,y,-.08)
