"""Second check of Lemmas C and D of research/universal/ball_cage.md on the full solids.

Draws random captive poses, most of them turned as far as the trays allow, for five sizes of
graph. Every body is a union of boxes in its own coordinates. Pairs are compared by separating
axes. Prints the largest angles times k/D, the front end of the thick stem in block
coordinates, and the least gap of every pair that Lemma D says never touches, divided by D.
The thin stem against the maze is not included. Needs numpy, about two minutes.
"""
import numpy as np, math, itertools, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
eps,L,h,w=.05,12.,1.05,.6
def rot(ax,t):
    K=np.array([[0,-ax[2],ax[1]],[ax[2],0,-ax[0]],[-ax[1],ax[0],0]])
    return np.eye(3)+math.sin(t)*K+(1-math.cos(t))*K@K
def axis():
    r=rng.integers(4)
    a=rng.normal(size=3)
    if r==1: a[0]*=.01
    if r==2: a[rng.integers(3)]*=.001
    if r==3: a=np.eye(3)[rng.integers(3)]*rng.choice([-1,1])+rng.normal(size=3)*1e-3
    return a/np.linalg.norm(a)
def pose(k,lo,hi):
    """largest (or random) angle with a cube of half width k in tray [lo-k,hi+k]; returns R,t, centre."""
    ax=axis(); a,b=0.,.25
    size=hi-lo
    f=lambda t:(2*k*np.abs(rot(ax,t)).sum(1)<=2*k+size).all()
    for _ in range(60):
        c=(a+b)/2
        if f(c): a=c
        else: b=c
    t=a*(1 if rng.random()<.7 else rng.random())
    R=rot(ax,t); room=k*(np.abs(R).sum(1)-1)
    l,u=lo+room,hi-room; l=np.minimum(l,(l+u)/2);u=np.maximum(u,l)
    s=rng.random(3); s=np.where(rng.random(3)<.4,np.round(s),s)
    return R,t,l+s*(u-l)
def sep(c1,R1,e1,c2,R2,e2):
    """max signed gap over the 15 axes of two boxes (>0 disjoint)."""
    d=c2-c1; best=-1e99
    ax=[*R1.T,*R2.T]+[np.cross(a,b) for a in R1.T for b in R2.T]
    for a in ax:
        n=np.linalg.norm(a)
        if n<1e-9: continue
        a=a/n
        best=max(best,abs(a@d)-np.abs(a@R1)@e1-np.abs(a@R2)@e2)
    return best
def box(b): 
    b=np.array(b,float); return (b[:,0]+b[:,1])/2,(b[:,1]-b[:,0])/2
def run(n,m,N):
    D=4*(n+m)+40; k2=200*D;k1=400*D; top=4*m+4
    I1=np.array([[-eps,L+eps],[-2*eps,top+2*eps],[-eps,eps]]); I2=np.array([[-eps,eps],[-eps,eps],[-4*n-1,-3]])
    q_=k2/4
    frame=[]
    for a in range(3):
        for s1 in (-1,1):
            for s2 in (-1,1):
                b=[None]*3; o=[i for i in range(3) if i!=a]
                b[a]=(-k1,k1)
                for i,s in zip(o,(s1,s2)): b[i]=(k1-q_,k1) if s>0 else (-k1,-k1+q_)
                frame.append(b)
    cross=[(-k1,-k1+q_),(-k2/8,k2/8),(-k1,k1)]
    thick=[(-k1+q_,-20),(-D,D),(-D,D)]
    hand=[(-k1-k2,-k1),(-D,D),(-D,D)]
    thin=[(-20,-.9),(-.25,.25),(-.25,.25)]
    P1=dict(cross=[cross],thick=[thick],hand=[hand],frame=frame)
    rod=[(k2,5*k2),(-D,D),(-D,D)]
    far=k2/2
    # block front ring (pocket walls) and maze slab; the maze front face at x=-2 as full box |y|,|z|<=k2
    ring=[[(-k2,-2),(far,k2),(-k2,k2)],[(-k2,-2),(-k2,-far),(-k2,k2)],[(-k2,-2),(-far,far),(far,k2)],[(-k2,-2),(-far,far),(-k2,-far)]]
    slab=[(-2,k2),(-k2,k2),(-k2,k2)]
    P2=dict(ring=ring,slab=[slab],rod=[rod])
    th=k2/8
    def shell(I,k,front,bore):
        lo=I[:,0]-k; hi=I[:,1]+k; out=[]
        big=1e9
        o=[(lo[i]-th,hi[i]+th) for i in range(3)]
        for (x,g) in (((lo[0]-th,lo[0]),front),((hi[0],hi[0]+th),bore)):
            out+= [[x,(g,o[1][1]),o[2]],[x,(o[1][0],-g),o[2]],[x,(-g,g),(g,o[2][1])],[x,(-g,g),(o[2][0],-g)]]
        out+=[[o[0],(hi[1],o[1][1]),o[2]],[o[0],(o[1][0],lo[1]),o[2]],[o[0],o[1],(hi[2],o[2][1])],[o[0],o[1],(o[2][0],lo[2])]]
        return out
    inner=shell(I2,k2,k2/2,k2/4); outer=shell(I1,k1,k2/2,k2/4)
    x0=I2[0,1]+k2+th;x1=I1[0,1]+k1
    g=k2/4;G=k2/2
    col=[[(x0,x1),(g,G),(-G,G)],[(x0,x1),(-G,-g),(-G,G)],[(x0,x1),(-g,g),(g,G)],[(x0,x1),(-g,g),(-G,-g)]]
    best={}; t1=t2=0; tilt=0; front=-1e9; cube=1e9; qlo=np.full(3,1e9); qhi=-qlo
    for it in range(N):
        R,a,v=pose(k1,I1[:,0],I1[:,1]); Q,b,u=pose(k2,I2[:,0],I2[:,1])
        t1=max(t1,a*k1/D);t2=max(t2,b*k2/D)
        tilt=max(tilt,D*np.linalg.norm(R[:,0]-Q[:,0]))
        q=Q.T@(v-u); qlo=np.minimum(qlo,q);qhi=np.maximum(qhi,q)
        # thick stem's front face in block coordinates
        for y in (-D,D):
            for z in (-D,D): front=max(front,(Q.T@(v+R@np.array([-20,y,z])-u))[0])
        def rel(name,A,pa,Ra,Bs,pb,Rb):
            for x in A:
                c,e=box(x)
                for y in Bs:
                    c2,e2=box(y)
                    s=sep(pa+Ra@c,Ra,e,pb+Rb@c2,Rb,e2)
                    best[name]=min(best.get(name,1e99),s/D)
        I=np.eye(3);O=np.zeros(3)
        if it<N//10:
            for nm,A in P1.items():
                if nm!='frame' and nm!='cross': rel(nm+'-outer',A,v,R,outer,O,I)
                rel(nm+'-inner',A,v,R,inner,O,I); rel(nm+'-col',A,v,R,col,O,I)
                for nb,Bb in P2.items():
                    if nm=='thick' and nb=='slab': continue
                    rel(nm+'-'+nb,A,v,R,Bb,u,Q)
            rel('rod-inner',[rod],u,Q,inner,O,I);rel('rod-outer',[rod],u,Q,outer,O,I);rel('rod-col',[rod],u,Q,col,O,I)
        rel('thick-slab',[thick],v,R,[slab],u,Q)
    print(f"n={n} m={m} D={D}: angle*k/D cage {t1:.3f} block {t2:.3f}; D*|Re1-Qe1| {tilt:.4f}; thick front max x {front:.3f}")
    print("  q range",qlo.round(4),qhi.round(4)," old crude front bound",round(12.1-20+.015*2**.5*D,2))
    print("  min gaps / D:",{k:round(v,3) for k,v in sorted(best.items(),key=lambda z:z[1])})
for n,m,N in ((2,2,2000),(5,12,2000),(100,300,2000),(3000,10,2000),(3,5000,2000)): run(n,m,N)
