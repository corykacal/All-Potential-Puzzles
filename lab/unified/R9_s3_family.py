"""Referee R9. Explicit transverse immersions b_k(s)=(s^k, c Im s), 0<c<k, of S^3 in SU(2) |x R^3 (the double cover of SE(3)).
Left-invariant forms: omega=q^{-1}dq, tau=q^{-1}(dx)q.  Checks: omega+tau is a coframe (so b_k is transverse to V={omega+tau=0});
counts double points: same sheet b_k(s)=b_k(t), and other sheet b_k(s)=(-1)b_k(t), after a generic perturbation that keeps transversality."""
import numpy as np
rng=np.random.default_rng(5)
def qm(a,b):
    a0,a1,a2,a3=a.T; b0,b1,b2,b3=b.T
    return np.c_[a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0]
def cj(a): return a*np.array([1,-1,-1,-1])
def sph(n): x=rng.normal(size=(n,4)); return x/np.linalg.norm(x,axis=1)[:,None]
U=np.eye(4)[1:]
def move(s,w): # s*exp(w)
    r=np.linalg.norm(w,axis=1)[:,None]; return qm(s,np.c_[np.cos(r),np.sinc(r/np.pi)*w])
Lp=None
def b(s,k,c,eps):
    q=np.tile(np.eye(4)[0],(len(s),1))
    for _ in range(k): q=qm(q,s)
    mon=np.c_[s,s[:,[0]]*s[:,1:],s[:,[1]]*s[:,2:],s[:,[2]]*s[:,3:],s*s]     # smooth generic perturbation
    x=c*s[:,1:]+eps*mon@Lp[0]; q=q+eps*mon@Lp[1]; return np.c_[q/np.linalg.norm(q,axis=1)[:,None],x]
def coframe(s,k,c,eps,h=1e-5):
    B=b(s,k,c,eps); D=np.zeros((len(s),3,3))
    for a in range(3):
        w=np.tile(U[a][1:],(len(s),1)); d=(b(move(s,h*w),k,c,eps)-b(move(s,-h*w),k,c,eps))/2/h
        D[:,:,a]=(qm(cj(B[:,:4]),d[:,:4])+qm(qm(cj(B[:,:4]),np.c_[np.zeros(len(s)),d[:,4:]]),B[:,:4]))[:,1:]
    return np.linalg.det(D)
def count(k,c,eps,sheet,n=3000):
    s,t=sph(n),sph(n); sg=np.r_[np.full(4,sheet),np.ones(3)]
    f=lambda s,t:b(s,k,c,eps)-b(t,k,c,eps)*sg
    for it in range(35):
        F=f(s,t); J=np.zeros((n,7,6)); h=1e-6
        for a in range(3):
            w=np.tile(U[a][1:],(n,1)); J[:,:,a]=(f(move(s,h*w),t)-f(move(s,-h*w),t))/2/h; J[:,:,3+a]=(f(s,move(t,h*w))-f(s,move(t,-h*w)))/2/h
        JT=J.transpose(0,2,1); st=-np.linalg.solve(JT@J+1e-11*np.eye(6),JT@F[:,:,None])[:,:,0]; st*=np.minimum(1,.3/(1e-30+np.linalg.norm(st,axis=1)))[:,None]
        s=move(s,st[:,:3]); t=move(t,st[:,3:])
    ok=(np.linalg.norm(f(s,t),axis=1)<1e-8)&(np.linalg.norm(s-t,axis=1)>1e-3); P=[]
    for a,z in zip(s[ok],t[ok]):
        if not any(min(np.abs(a-p).sum()+np.abs(z-q).sum(),np.abs(a-q).sum()+np.abs(z-p).sum())<1e-3 for p,q in P): P.append((a,z))
    return len(P)
for k in (1,2,3,4):
    c=.6*k; row=[]
    for rep in range(2):
        Lp=(rng.normal(size=(14,3)),rng.normal(size=(14,4))); eps=.01
        m=coframe(sph(5000),k,c,eps); same=count(k,c,eps,1.); other=count(k,c,eps,-1.); row.append((round(float(m.min()),3),same,other))
    print("degree",k,"(min det of the coframe, double points on the same sheet, on the other sheet):",row, "expected parities",((k+1)%2,k%2))
