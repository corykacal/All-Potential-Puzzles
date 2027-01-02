import numpy as np, itertools, sys
from scipy.optimize import linprog
rng=np.random.default_rng(5)
nrm=lambda M:np.abs(M).sum(1).max()
def tray(R,slack,name,n=600):
    best=0;q=0; ts=np.geomspace(1e-9,.12,2500)
    for k in range(n):
        if k<3: d=np.eye(3)[k]
        elif k<200: d=rng.normal(size=3); d[rng.integers(3)]=0
        else: d=rng.normal(size=3)*(10.0**rng.uniform(-4,0,3))
        d=d/np.linalg.norm(d)
        K=np.array([[0,-d[2],d[1]],[d[2],0,-d[0]],[-d[1],d[0],0]])
        D=np.sin(ts)[:,None,None]*K+(2*np.sin(ts/2)**2)[:,None,None]*(K@K)
        A=np.abs(D); al=A.sum(2).max(1)
        e=np.stack([R*D[:,0,0]+R*A[:,0,1]+A[:,0,2],R*D[:,1,1]+R*A[:,1,0]+A[:,1,2],R*(A[:,2,0]+A[:,2,1])+D[:,2,2]],1)
        ok=(al<=1/8)&np.all(2*e<=np.array(slack),1)
        if ok.any(): best=max(best,(al[ok]*R).max()); q=max(q,(-e[ok]).max()*R)
    print(f'{name:18s} R={R}: max R|U-I|={best:.4f}, max R*(centre beyond its box)={q:.4f}',flush=True)
    return best,q
for R in (100.001,1000.):
    assert tray(R,(0,0,1),'bar, stroke 1')[0]==0
    assert 0<tray(R,(1,1,0),'plate, stroke 1')[0]<2
    b,q=tray(R,(2,2,2),'box [-1,1]^3'); assert b<=6 and q<=8
def Dstar(B):
    m=0
    for c in itertools.combinations(range(len(B)),4):
        for k in c:
            m=max(m,nrm(np.linalg.inv((B[[x for x in c if x!=k]]-B[k]).T)))
    return m
def cross(b): return np.array([[0,b[2],-b[1]],[-b[2],0,b[0]],[b[1],-b[0],0]])
def lp(B,us):
    """global minimum over infinitesimal rotations w with |[w]x|=1 and shifts of max sup distance from bank h to line us[h]"""
    n=len(B); best=9e9
    N=7+n                         # w,q,t,s_h
    A=[];
    for h in range(n):
        r=np.zeros((3,N)); r[:,:3]=cross(B[h]); r[:,3:6]=np.eye(3); r[:,7+h]=-us[h]
        for sg in(1,-1):
            x=sg*r; x[:,6]=-1; A.append(x)
    A=np.vstack(A); rows=[(1,2),(0,2),(0,1)]
    ex=[]
    for i,j in rows:
        for a in(1,-1):
            for b in(1,-1):
                r=np.zeros(N); r[i]=a; r[j]=b; ex.append(r)
    A2=np.vstack([A]+ex); b2=np.r_[np.zeros(len(A)),np.ones(12)]
    c=np.zeros(N); c[6]=1
    for i,j in rows:
        for b in(1,-1):          # overall sign of w is free
            e=np.zeros((1,N)); e[0,i]=1; e[0,j]=b
            r=linprog(c,A2,b2,e,[1],bounds=[(None,None)]*N,method='highs')
            if r.status==0: best=min(best,r.fun)
    return best
E3=np.eye(3)
fam={'one ray':[[1,.3,.6]],'one axis ray':[[1,0,0]],'two opposite':[[1,0,0],[-1,0,0]],'two generic':[[1,.3,.6],[.2,1,.5]],
 'two nearly equal':[[1,.3,.6],[1,.301,.6]],'three coplanar':[[1,0,0],[0,1,0],[1,1,0]],'three generic':[[1,.3,.6],[.2,1,.5],[.7,.1,1]],'single point 0':[[0,0,1.]]}
for n,us in fam.items():
    us=np.array(us,float); M=len(us); nb=3*M+1
    B=np.array([[h,h*h,h**3] for h in range(1,nb+1)],float); D=Dstar(B)
    asg=list(itertools.product(range(M),repeat=nb)) if M<3 else [rng.integers(0,M,nb) for _ in range(150)]
    best=min(lp(B,us[list(a)]) for a in asg)
    print(f'{n:17s} {nb} banks, {len(asg)} assignments: min distance/(L|U-I|)={best:.3e}, proof needs {1/(36*D):.3e}',flush=True); assert best>=1/(36*D)
# worst case of the same bound at remote bank numbers (banks are numbered globally)
for hs in([1,2,3,4],[1,2,3,40],[37,38,39,40],[10,20,30,40]):
    B=np.array([[h,h*h,h**3] for h in hs],float); D=Dstar(B)
    best=min(lp(B,np.array([u]*4,float)) for u in ([1,.3,.6],[1,0,0],[0,0,1],[0,1,0]))
    print('banks',hs,f'min {best:.3e}, proof needs {1/(36*D):.3e}'); assert best>=1/(36*D)
# coordinate pair certificate
for A,C in(([1,2,3,4],[5,6,7,8]),([37,38,39,40],[1,2,3,4])):
    Bs=[np.array([[h,h*h,h**3] for h in H],float) for H in(A,C)]; D=max(map(Dstar,Bs)); best=9e9
    for k in((0,1),(0,2),(1,2),(1,0),(2,0),(2,1)):
        R=[];                     # w(3), c1, c2, t
        for m in(0,1):
            for b in Bs[m]:
                r=np.zeros(6); r[:3]=cross(b)[k[m]]; r[3+m]=1
                for s in(1,-1): x=s*r; x[5]=-1; R.append(x)
        ex=[]
        for i,j in((1,2),(0,2),(0,1)):
            for a in(1,-1):
                for b in(1,-1): r=np.zeros(6); r[i]=a;r[j]=b; ex.append(r)
        for i,j in((1,2),(0,2),(0,1)):
            for b in(1,-1):
                e=np.zeros((1,6)); e[0,i]=1;e[0,j]=b
                r=linprog([0,0,0,0,0,1],np.array(R+ex),np.r_[np.zeros(len(R)),np.ones(12)],e,[1],bounds=[(None,None)]*6,method='highs')
                if r.status==0: best=min(best,r.fun)
    print('coordinate pair',A,C,f'min {best:.3e}, proof needs {1/(36*D):.3e}'); assert best>=1/(36*D)
