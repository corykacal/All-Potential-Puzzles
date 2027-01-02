"""Box of PlatesOnRods.lean (N=2 plates p,q, M rods), shapes copied from Plan.hollow/rod/plate.
Rules: lane 0: p=0 or q=1; lane M-1: q=0 or p=1; lanes between: p=1 or p=0 (always true, rod without arms).
Legal positions: p=q, so 00 and 11 are not joined by moves. Every part is trimmed by e on its outside.
Checks a path in which plate p LEANS (turns about z) and the box goes from 00 to 11.
Certified between samples: parts are tested trimmed only by e-mu, and no point moves more than mu between samples."""
import sys, itertools, math
import numpy as np
M=int(sys.argv[1]); e=float(sys.argv[2]); mu=float(sys.argv[3]); N=2
P,Q=0,1
F=[[(P,False),(Q,True)]]+[[(P,True),(P,False)]]*(M-2)+[[(Q,False),(P,True)]]
ch=lambda c,k:(c+c+c)[k]
sharp=lambda c:not any((i,not b) in c for i,b in c)
stop=lambda r,k,i: ch(F[r],k)[0]==i
named=lambda r,i:any(stop(r,k,i) for k in range(3))
arm=lambda r,y: sharp(F[r]) and any(y==3*i+(1 if b else 2) for i,b in F[r])
win=lambda x,z:0<=x<8*M and 2<=x%8<=3 and 0<=z<=1
def hollow(x,y,z):
    return (0<=y<3*N and y%3!=0 and -1-y//3<=x<=8*M and -1<=z<=3+N-y//3) or (0<=y<=3*N and y%3==0 and win(x,z)) or \
     (y in(-1,3*N+1) and 0<=x<8*M and 2<=x%8<=5 and 0<=z<=1) or (y<=-2 and -1-x//8<=y and win(x,z)) or \
     (3*N+2<=y and y<=3*N+M-x//8 and win(x,z))
def rod(r,x,y,z):
    return z==0 and ((x==8*r+2 and -1-r<=y<=3*N+M-r) or (y in(-1,3*N+1) and x in(8*r+3,8*r+4)) or (arm(r,y) and x in(8*r,8*r+1,8*r+3,8*r+4)))
def plate(i,x,y,z):
    if not(y==3*i+1 and -1-i<=x<=8*M and -1<=z<=3+N-i): return False
    r=x//8
    return x<0 or x==8*M or z==-1 or z>=2 or x%8>=6 or ((x%8<=1 or x%8>=4) and not named(r,i)) or (x%8==0 and z==0 and stop(r,0,i)) or \
      (x%8==5 and z==0 and stop(r,1,i)) or (x%8 in(0,5) and z==1 and stop(r,2,i))
X=range(-1-N-1,8*M+3);Y=range(-1-M-1,3*N+M+3);Z=range(-3,N+6)
def cells(f): return {(x,y,z) for x in X for y in Y for z in Z if f(x,y,z)}
def maxboxes(S):
    """maximal axis-parallel boxes of cells inside S"""
    S=set(S); out=set()
    xs=sorted({c[0] for c in S}); 
    def full(b): return all((x,y,z) in S for x in range(b[0],b[1]) for y in range(b[2],b[3]) for z in range(b[4],b[5]))
    # grow from every cell in all orders
    for c in S:
        for order in itertools.permutations(range(6)):
            b=[c[0],c[0]+1,c[1],c[1]+1,c[2],c[2]+1]
            for d in order:
                while True:
                    n=list(b); n[d]+= 1 if d%2 else -1
                    lay=list(n)
                    if d%2: lay[d-1]=b[d]
                    else: lay[d+1]=b[d]
                    if full(lay): b=n
                    else: break
            out.add(tuple(b))
    return out
def maxplate(S):
    """plates are one cell thick: maximal rectangles by brute force in x,z"""
    y=next(iter(S))[1]; T={(x,z) for x,_,z in S}; x0=min(a for a,_ in T);x1=max(a for a,_ in T)+1;z0=min(b for _,b in T);z1=max(b for _,b in T)+1
    R=[]
    for a in range(z0,z1):
        for b in range(a+1,z1+1):
            ok=[all((x,z) in T for z in range(a,b)) for x in range(x0,x1)]
            x=x0
            while x<x1:
                if ok[x-x0]:
                    s=x
                    while x<x1 and ok[x-x0]: x+=1
                    R.append((s,x,y,y+1,a,b))
                else: x+=1
    return {r for r in R if not any(t!=r and t[0]<=r[0] and t[1]>=r[1] and t[4]<=r[4] and t[5]>=r[5] for t in R)}
H=cells(hollow)
plates=[cells(lambda x,y,z,i=i:plate(i,x,y,z)) for i in range(N)]
rods=[cells(lambda x,y,z,r=r:rod(r,x,y,z)) for r in range(M)]
W=[(x,y,z) for x in X for y in Y for z in Z if (x,y,z) not in H]
ee=e-mu
def boxes(B): 
    B=np.array(sorted(B),float); c=(B[:,0::2]+B[:,1::2])/2; h=(B[:,1::2]-B[:,0::2])/2-ee
    return c,h
PB=[boxes(maxplate(p)) for p in plates]; RB=[boxes(maxboxes(r)) for r in rods]
# walls as runs along x
runs=[]
for y in Y:
    for z in Z:
        xs=[x for x in X if (x,y,z) not in H]; s=None
        for x in X:
            if (x,y,z) not in H:
                if s is None: s=x
                last=x
            elif s is not None: runs.append((s,last+1,y,y+1,z,z+1)); s=None
        if s is not None: runs.append((s,last+1,y,y+1,z,z+1))
Wb=np.array(runs,float); WC=(Wb[:,0::2]+Wb[:,1::2])/2; WH=(Wb[:,1::2]-Wb[:,0::2])/2
def depth(A,RA,B,RB_):
    """largest over pairs of min over 15 axes of overlap; >0 means interiors meet"""
    ca,ha=A; cb,hb=B
    axes=[RA[:,k] for k in range(3)]+[RB_[:,k] for k in range(3)]
    for i in range(3):
        for j in range(3):
            v=np.cross(RA[:,i],RB_[:,j]); n=np.linalg.norm(v)
            if n>1e-9: axes.append(v/n)
    best=np.full((len(ca),len(cb)),np.inf)
    for a in axes:
        ra=ha@abs(RA.T@a); rb=hb@abs(RB_.T@a)
        g=ra[:,None]+rb[None,:]-abs((ca@a)[:,None]-(cb@a)[None,:])
        best=np.minimum(best,g)
    return best.max()
I=np.eye(3)
Wd=8*M+2; Wp=Wd-2*ee; Tp=1-2*ee
# lean angle and height
lo=(1-2*ee-0)/(8*M-2)
best=None
for s in np.linspace(0.5/(8*M),1.6/(8*M-2),4000):
    c=math.sqrt(1-s*s)
    yl=max(1.0,2-ee-(8*M-2)*s); yh=min(2+ee-(2-2*ee)*s-Tp*c, 3-Wp*s-Tp*c)
    m=min(yh-yl, Wd-(Wp*c+Tp*s))
    if best is None or m>best[0]: best=(m,s,(yl+yh)/2)
print("slack of the leaning pose",best)
ths=math.asin(best[1]); ys=best[2]
mxf=max(math.hypot(Wp,Tp)-Wd,0); assert best[0]>0 and mxf==0
def posep(th,y0):
    R=np.array([[math.cos(th),-math.sin(th),0],[math.sin(th),math.cos(th),0],[0,0,1]])
    x0=(-1+Tp*math.sin(th)+ (8*M+1)-Wp*math.cos(th))/2  # body corner (u=0,v=0)
    corner=np.array([-1+ee,1+ee,0.]); t=np.array([x0,y0,0.])-R@corner; return R,t
def put(B,R,t): c,h=B; return (c@R.T+t,h)
def states():
    k0=[0.]*M; 
    def st(th,y0,dxA,dxB,tq):
        d=[0.]*M; d[0]=dxA; d[-1]=dxB
        return (posep(th,y0),(I,np.array([0,tq,0.])),d)
    n=max(4,int(1.5/mu)) 
    L=np.linspace(0,1,n+1)
    for s in L: yield "lean",st(s*ths,(1-s)*(1+ee)+s*ys,0,0,0)
    for s in L: yield "rodB",st(ths,ys,0,s,0)
    for s in L: yield "q",st(ths,ys,0,1,s)
    for s in L: yield "rodA",st(ths,ys,s,1,1)
    for s in L[::-1]: yield "straighten",st(s*ths,(1-s)*(2+ee)+s*ys,1,1,1)
worst={}; prev=None; step=0
for name,(pp,qq,d) in states():
    parts=[(put(PB[0],*pp),pp[0]),(put(PB[1],*qq),qq[0])]+[(put(RB[r],I,np.array([d[r],0,0.])),I) for r in range(M)]
    w=-9
    for B,R in parts: w=max(w,depth(B,R,(WC,WH),I))
    for (B,R),(C,S) in itertools.combinations(parts,2): w=max(w,depth(B,R,C,S))
    worst[name]=max(worst.get(name,-9),w)
    V=np.array([[x,y,z] for x in(-1,8*M+1) for y in(1,2) for z in(-1,6)],float)
    cur=np.concatenate([V@pp[0].T+pp[1],qq[1][None],np.array(d)[:,None]*[1,0,0]])
    if prev is not None: step=max(step,np.linalg.norm(cur-prev,axis=1).max())
    prev=cur
print("M",M,"trim",e,"gap 2e",2*e,"GridMotion number (N+M+1)*2e =",(N+M+1)*2*e)
print("worst overlap per phase (<=1e-9 is legal):",worst)
print("largest move of a point between samples",step,"mu",mu,"certified",step<=mu and max(worst.values())<=1e-9)
