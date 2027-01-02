import math, random
rng=random.Random(3)
# room in own coordinates: chamber [0,6]x[0,6], neck [1,5]x[-3,0], corridor below -3 (treated as open)
def inroom(x,y): return (0<=x<=6 and 0<=y<=6) or (1<=x<=5 and y<=0)
def legal(cx,cy,th,half):
    c,s=math.cos(th),math.sin(th)
    V=[(cx+c*a-s*b,cy+s*a+c*b) for a,b in ((-half,-half),(half,-half),(half,half),(-half,half))]
    for i in range(4):
        (x0,y0),(x1,y1)=V[i],V[(i+1)%4]
        for k in range(21):
            t=k/20
            if not inroom(x0+t*(x1-x0),y0+t*(y1-y0)): return None
    return V
# connected motion: random walk with small steps of the square plug (side 5), pulled down
low=9; lowc=9; n=0
for start in range(20):
    p=(2.5+rng.random(),2.5+rng.random(),0.0)
    for it in range(60000):
        sc=10**rng.uniform(-4,-0.5)
        q=(p[0]+rng.gauss(0,sc),p[1]+rng.gauss(0,sc)-0.2*sc*rng.random(),p[2]+rng.gauss(0,sc))
        V=legal(*q,2.5)
        if V:
            p=q; n+=1
            low=min(low,min(y for _,y in V)); lowc=min(lowc,p[1])
print("square plug: lowest corner",low,"lowest centre",lowc,"accepted",n)
# disc plug and runner disc both in the room, runner centre at mid height
best=0
for _ in range(10**6):
    rx=rng.uniform(1.5,4.5)
    px=rng.uniform(2.5,3.5); py=rng.uniform(0,6)
    if min(math.hypot(px-1,py),math.hypot(px-5,py))<2.5 or py>3.5+1: continue
    if py>3.5 and min(math.hypot(px-1,6-py),math.hypot(px-5,6-py))<2.5: continue
    best=max(best,math.hypot(rx-px,3-py))
print("largest distance of centres with runner at mid height",best,"needed",4)
# same shadow law
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def rot(w,x):
    th=math.sqrt(dot(w,w))
    if th==0: return x
    k=tuple(a/th for a in w); kx=cross(k,x); kd=dot(k,x)
    return tuple(x[i]*math.cos(th)+kx[i]*math.sin(th)+k[i]*kd*(1-math.cos(th)) for i in range(3))
bad=0
for _ in range(20000):
    x1=[rng.gauss(0,1) for _ in range(3)]; x2=[rng.gauss(0,1) for _ in range(3)]
    n_=[rng.gauss(0,1) for _ in range(3)]; l=math.sqrt(dot(n_,n_)); n_=[a/l for a in n_]
    d=[a-b for a,b in zip(x1,x2)]
    m=cross(d,n_) # n.(w x d)= w.(d x n)
    mm=dot(m,m)
    if mm<1e-2: continue
    w=[2*a/mm for a in m]
    lam=1-dot(n_,cross(w,x1))
    t=1e-5
    f=[]
    for x in (x1,x2):
        y=rot([t*a for a in w],x)
        f.append(dot(n_,[y[i]-x[i]+t*lam*n_[i] for i in range(3)]))
    if not (f[0]>0>f[1]): bad+=1
print("shadow law failures",bad)
