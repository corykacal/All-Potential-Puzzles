# tray bounds and rotation locks, attacked by optimisation
import numpy as np, itertools, sys
from scipy.optimize import minimize
from scipy.spatial.transform import Rotation as Ro
rng=np.random.default_rng(5)
def UmI(w):
    # accurate U-I for tiny rotations (Rodrigues)
    a=np.linalg.norm(w); K=np.array([[0,-w[2],w[1]],[w[2],0,-w[0]],[-w[1],w[0],0]])
    s=np.sinc(a/np.pi); c=0.5*np.sinc(a/2/np.pi)**2
    return s*K+c*K@K
nrm=lambda M:np.abs(M).sum(1).max()
# 1. tray bounds. excess(i) = E_i - nominal half extent, computed without cancellation
def excess(w,R):
    D=UmI(w)
    e=np.array([R*(D[i,i] if i<2 else 0)+R*sum(abs(D[i,j]) for j in(0,1) if j!=i)+(abs(D[i,2]) if i<2 else D[2,2]) for i in range(3)])
    return e,D     # E1-R, E2-R, E3-1
def tray(R,slack,name,n=3000):
    best=0;q=0
    ts=np.geomspace(1e-9,.12,1500)
    for _ in range(n//10):
        d=rng.normal(size=3)*(10.0**rng.uniform(-3,0,3) if rng.random()<.7 else 1); d/=np.linalg.norm(d)
        K=np.array([[0,-d[2],d[1]],[d[2],0,-d[0]],[-d[1],d[0],0]])
        D=np.sin(ts)[:,None,None]*K+(2*np.sin(ts/2)**2)[:,None,None]*(K@K)
        al=np.abs(D).sum(2).max(1); A=np.abs(D)
        e=np.stack([R*D[:,0,0]+R*A[:,0,1]+A[:,0,2],R*D[:,1,1]+R*A[:,1,0]+A[:,1,2],R*(A[:,2,0]+A[:,2,1])+D[:,2,2]],1)
        ok=(al<=1/8)&np.all(2*e<=np.array(slack),1)
        if ok.any(): best=max(best,(al[ok]*R).max()); q=max(q,(-e[ok]).max()*R)
    print(f'{name:22s} R={R}: max R*|U-I|={best:.4f}  max R*(centre beyond box)={q:.4f}',flush=True)
    return best,q
for R in (100.001,1000.):
    b,_=tray(R,(0,0,1),'bar, stroke 1'); assert b==0
    b,_=tray(R,(1,1,0),'plate, stroke 1'); assert b<2
    b,q=tray(R,(2,2,2),'box [-1,1]^3'); assert b<=6 and q<=8
# 2. moment curve locks: claimed  max_h dist(d_h,T)/|U-I| >= L/(36 D*)
def Dstar(hs):
    B=np.array([[h,h*h,h**3] for h in hs],float); m=0
    for c in itertools.combinations(range(len(hs)),4):
        for k in range(4):
            o=[x for x in c if x!=c[k]]
            m=max(m,nrm(np.linalg.inv((B[o]-B[c[k]]).T)))
    return B,m
def dseg(p,u):
    # sup distance to the supporting line (weaker than the segment, so a stronger attack)
    f=lambda t:np.abs(p-t*u).max()
    u2=u@u
    # linear program in one variable: candidates where two signed coordinates agree
    best=f(0)
    for i in range(3):
        for s in(1,-1):
            for j in range(3):
                den=u[i]-s*u[j]
                if abs(den)>1e-14: best=min(best,f((p[i]-s*p[j])/den))
        if abs(u[i])>1e-14: best=min(best,f(p[i]/u[i]))
    return best
def attack_ray(us,nb,tries=8,first=1):
    M=len(us); hs=list(range(first,first+nb)); B,D=Dstar(hs) if nb>=4 else (np.array([[h,h*h,h**3] for h in hs],float),None)
    best=9e9
    for asg in range(tries):
        a=rng.integers(0,M,nb)   # banks assigned to lines: least squares null vector then polish
        rows=[]
        for h in range(nb):
            u=us[a[h]]/np.linalg.norm(us[a[h]]); P=np.eye(3)-np.outer(u,u); b=B[h]
            K=np.array([[0,b[2],-b[1]],[-b[2],0,b[0]],[b[1],-b[0],0]]) # w x b
            rows.append(np.hstack([P@K,P]))
        V=np.linalg.svd(np.vstack(rows))[2]
        x0=V[rng.integers(3,6)] if asg%3 else V[5]
        w=x0[:3]; s=np.linalg.norm(w)
        if s<1e-9: continue
        x0=x0/s
        def g(x):
            w=x[:3]/np.linalg.norm(x[:3]); t=1e-6
            E=UmI(w*t); al=nrm(E)
            return max(min(dseg(x[3:]+E@b/al,u) for u in us) for b in B)
        r=minimize(g,x0,method='Nelder-Mead',options=dict(maxiter=500,fatol=1e-10,xatol=1e-10))
        best=min(best,r.fun)
    return best,D
e=np.eye(3)
fam={'one ray':[e[0]],'two opposite':[e[0],-e[0]],'two generic':[np.array([1,.3,.6]),np.array([.2,1,.5])],
 'two nearly equal':[np.array([1,.3,.6]),np.array([1,.301,.6])],'three coplanar':[np.array([1,0,0.]),np.array([0,1,0.]),np.array([1,1,0.])],
 'three generic':[np.array([1,.3,.6]),np.array([.2,1,.5]),np.array([.7,.1,1])]}
for n,us in fam.items():
    us=[np.array(u,float) for u in us]; M=len(us)
    full,D=attack_ray(us,3*M+1); less,_=attack_ray(us,3*M)
    print(f'{n:18s} banks {3*M+1}: min distance/(L|U-I|)={full:.3e}, proof needs >= {1/(36*D):.3e}, ok={full>=1/(36*D)};  with {3*M} banks {less:.1e}')
    assert full>=1/(36*D)
# coordinate certificate, axes k1,k2, four banks each
def coord(nb,tries=8):
    hs=list(range(1,2*nb+1)); B=np.array([[h,h*h,h**3] for h in hs],float)
    D=max(Dstar(hs[:nb])[1],Dstar(hs[nb:])[1]) if nb>=4 else None
    best=9e9
    for k1,k2 in((0,1),(0,2),(1,2)):
        for _ in range(tries):
            def g(x):
                w=x[:3]/np.linalg.norm(x[:3]); E=UmI(w*1e-6); al=nrm(E); v=(B@E.T)/al
                r=0
                for k,S in((k1,v[:nb]),(k2,v[nb:])): r=max(r,(S[:,k].max()-S[:,k].min())/2)
                return r
            r=minimize(g,rng.normal(size=3),method='Nelder-Mead',options=dict(maxiter=500,fatol=1e-12,xatol=1e-12)); best=min(best,r.fun)
    return best,D
b,D=coord(4); print(f'coordinate pair: min {b:.3e}, proof needs {1/(36*D):.3e}'); assert b>=1/(36*D)
# 3. yaw lock of the two mover device: copies in a row
def yaw(segs,copies,L=1.,tries=4000):
    """segs: functions z->xy. min over q,z,theta of max_j min_i |q+L j d - p_i(z)|/(L|d|)"""
    best=9e9
    for _ in range(tries):
        z=rng.random(); th=10**rng.uniform(-6,-1.5)*rng.choice([-1,1]); P=np.array([p(z) for p in segs])
        S=L*10**rng.uniform(-1,4)
        d=np.array([-2*np.sin(th/2)**2,np.sin(th)]); al=abs(d).sum()
        pts=np.array([j*S*d for j in range(copies)])
        # candidate q: midpoint of pairs (bank j at point i, bank k at point l)
        for j in range(copies):
            for k in range(copies):
                for i in range(len(P)):
                    for l in range(len(P)):
                        q=((P[i]-pts[j])+(P[l]-pts[k]))/2
                        best=min(best,max(np.abs(q+pt-P).max(1).min() for pt in pts)/(S*al))
    return best
V=rng.random((5,2)); hz=[0,.5,1,.5,0]
def seg(a,b,ha,hb): return lambda z:a+(b-a)*np.clip((z-ha)/(hb-ha),0,1)
G=[seg(V[i],V[i+1],hz[i],hz[i+1]) for i in range(4)]
for M in(1,2,3):
    y=yaw(G[:M],M+1,tries=150); print(f'yaw, {M} segments {M+1} copies: min distance/(L|U-I|) = {y:.4f}, proof needs more than 1/4'); assert y>=.25
