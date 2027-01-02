# real contact rods of the common point construction at thickness zero, with turning allowed
import numpy as np, itertools, time
from scipy.spatial import ConvexHull, HalfspaceIntersection
from scipy.optimize import linprog
from scipy.spatial.transform import Rotation as Ro
rng=np.random.default_rng(11)
C=np.array(list(itertools.product((-1,1),repeat=3)),float)
def normals(V):
    P=(np.array(V,float)[:,None]+C).reshape(-1,3); H=ConvexHull(P).equations[:,:3]
    H=H/np.abs(H).sum(1)[:,None]; W=[]
    for w in H:
        if all(np.abs(w-x).max()>1e-9 for x in W): W.append(w)
    return np.array(W)
def cheb(A,b):
    """max margin r with A x <= b - r (rows have one norm one)"""
    r=linprog([0,0,0,-1],np.c_[A,np.ones(len(A))],b,bounds=[(None,None)]*3+[(None,1)],method='highs')
    return (r.x[3],r.x[:3]) if r.status==0 else (-1,None)
def dist(d,T):
    """sup distance to the union"""
    best=9e9
    for V in T:
        n=len(V); V=np.array(V,float)
        A=np.r_[np.c_[-V.T,-np.ones(3)],np.c_[V.T,-np.ones(3)]]; b=np.r_[-d,d]
        r=linprog(np.r_[np.zeros(n),1],A,b,np.r_[np.ones(n),0][None],[1],bounds=[(0,None)]*n+[(0,None)],method='highs')
        best=min(best,r.fun)
    return best
class Bank:
    def __init__(s,T,c,rad=7.):
        s.T=T; W=[normals(V) for V in T]; h=[(w@np.array(V,float).T).max(1) for w,V in zip(W,T)]
        cube=np.r_[np.eye(3),-np.eye(3)]; c=np.array(c,float); s.P=[]; s.choices=0
        for ch in itertools.product(*[range(len(w)) for w in W]):
            s.choices+=1
            A=np.r_[cube,[-W[i][k] for i,k in enumerate(ch)]]; b=np.r_[np.full(6,rad),[-h[i][k] for i,k in enumerate(ch)]]
            r,x=cheb(A,b)
            if r<1e-7: continue
            e=x-c
            if np.abs(e[:2]).max()<1e-3: e=e+np.array([1e-2,0,0])*min(1,r)
            assert (A[6:]@e<0).all()            # cone condition, safe sweep
            e=e/np.abs(e[:2]).max(); s.P.append((A,b,e,x))
        s.B=41.
    def f(s,d): return max(0,max((b-A@d).min() for A,b,_,_ in s.P))
    def rod(s,k):
        """halfspaces of Q/2+[0,10B]e"""
        A,b,e,x=s.P[k]
        v=HalfspaceIntersection(np.c_[A,-b],x).intersections/2
        H=ConvexHull(np.r_[v,v+10*s.B*e]).equations; n=np.abs(H[:,:3]).sum(1)
        return H[:,:3]/n[:,None],-H[:,3]/n,np.r_[v,v+10*s.B*e]
def depth(R1,R2,U,d):
    """-R1 rotated by U and moved by d against R2"""
    A1,b1,_=R1; A2,b2,_=R2
    # x = d - U y, y in R1  ->  y = U^T(d-x)
    return cheb(np.r_[-A1@U.T,A2],np.r_[b1-A1@U.T@d,b2])[0]
S=[[0,0,0]]
fam={'segment':[[[0,0,0],[1,.3,.6]]],'axis segment':[[[0,0,0],[1,0,0]]],'vertical segment':[[[0,0,0],[0,0,1]]],
 'opposite segments':[[[0,0,0],[1,0,0]],[[0,0,0],[-1,0,0]]],'two rays':[[[0,0,0],[1,.3,.6]],[[0,0,0],[.2,1,.5]]],
 'point':[[[0,0,0]]],'triangle':[[[0,0,0],[1,.3,.6],[-.2,-1,-.5]]],
 'triangle and ray':[[[0,0,0],[1,.3,.6],[-.2,-1,-.5]],[[0,0,0],[.5,1,.2]]]}
for n,T in fam.items():
    bk=Bank(T,[0,0,0]); R=[bk.rod(k) for k in range(len(bk.P))]; C0=max(np.abs(r[2]).max() for r in R)
    # exactness with no rotation
    K=0;miss=0
    for _ in range(300):
        V=np.array(T[rng.integers(len(T))],float); on=rng.dirichlet(np.ones(len(V)))@V
        assert bk.f(on)<1e-9
        assert max(depth(r,r,np.eye(3),on) for r in R[:40])<1e-7
        d=rng.uniform(-6,6,3) if rng.random()<.3 else on+rng.normal(size=3)*10**rng.uniform(-4,0)
        d=np.clip(d,-6,6); D=dist(d,T); F=bk.f(d)
        assert (F>0)==(D>1e-12) or D<1e-9
        if D>1e-9: K=max(K,D/F)
    # rotated poses
    used=0;worst=9
    for _ in range(300):
        al=10**rng.uniform(-6,-1); w=rng.normal(size=3); w*=al/np.linalg.norm(w); U=Ro.from_rotvec(w).as_matrix(); a=np.abs(U-np.eye(3)).sum(1).max()
        if a>1/8: continue
        d=np.array(T[0][-1],float)*rng.random()+rng.normal(size=3)*C0*a*10**rng.uniform(0,1.3)
        if np.abs(d).max()>6: continue
        F=bk.f(d)
        if F>2*C0*a:
            k=max(range(len(bk.P)),key=lambda k:(bk.P[k][1]-bk.P[k][0]@d).min())
            g=depth(R[k],R[k],U,d); worst=min(worst,g/a/C0); used+=1; assert g>0
    print(f'{n:18s} choices {bk.choices}, patches {len(bk.P)}, C0={C0:.0f}, largest dist/f={K:.2f}, rotated poses past the bound {used}, all overlap (least depth/(C0|U-I|)={worst:.3f})',flush=True)
