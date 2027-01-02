# Minimizes the flow cost of research/travel/frame_exact.md over smooth changes of the flow with the charges fixed, for 17 arrangements. Needs numpy and scipy, about three minutes.
import numpy as np, sys
from scipy.special import ellipe, ellipk
from scipy.optimize import minimize
rng=np.random.default_rng(5)
n=24000
i=np.arange(n)+.5; z=1-2*i/n; ph=np.pi*(1+5**.5)*i
X=np.stack([np.sqrt(1-z*z)*np.cos(ph),np.sqrt(1-z*z)*np.sin(ph),z],1)
def rot():
    q=rng.normal(size=4);q/=np.linalg.norm(q);w,x,y,zz=q
    return np.array([[1-2*(y*y+zz*zz),2*(x*y-zz*w),2*(x*zz+y*w)],[2*(x*y+zz*w),1-2*(x*x+zz*zz),2*(y*zz-x*w)],[2*(x*zz-y*w),2*(y*zz+x*w),1-2*(x*x+y*y)]])
def Phi(r):
    m=r*r/(1+r*r); s=np.sqrt(1+r*r)
    P=2/np.pi*s*ellipe(m); d=(P-2/np.pi*ellipk(m)/s)/np.maximum(r,1e-9)
    return P,d
K=150
ci=np.arange(K)+.5; cz=1-2*ci/K; cp=np.pi*(1+5**.5)*ci
Cn=np.stack([np.sqrt(1-cz*cz)*np.cos(cp),np.sqrt(1-cz*cz)*np.sin(cp),cz],1)
def basis(Y,beta):
    d=Y@Cn.T; e=np.exp(beta*(d-1))*1.0
    # x cross grad
    B=np.cross(Y[:,None,:],Cn[None,:,:])*e[:,:,None]
    return B
def flow(Y,P,d):
    s=np.zeros_like(Y)
    for p,k in zip(P,d):
        c=Y@p; t=p-c[:,None]*Y; sn=np.linalg.norm(t,axis=1); sn=np.maximum(sn,1e-9)
        s+=k*(0.5*(1+c)/sn)[:,None]*(t/sn[:,None])
    return s
V=1.3226930981
def run(P,d,name):
    P=np.array(P,float);P/=np.linalg.norm(P,axis=1)[:,None]
    Y=X@rot().T; B=basis(Y,8.); S0=flow(Y,P,d)
    def f(a):
        S=S0+np.tensordot(B,a,(1,0)); r=np.linalg.norm(S,axis=1); v,dv=Phi(r)
        G=(dv/np.maximum(r,1e-9))[:,None]*S
        return v.mean(), np.einsum('ijk,ik->j',B,G)/n
    v0=f(np.zeros(K))[0]
    o=minimize(f,np.zeros(K),jac=True,method='L-BFGS-B',options=dict(maxiter=120))
    print(f"{name:42s} start {v0:.4f}  minimised {o.fun:.4f}  minus V {o.fun-V:+.4f}",flush=True)
N=[0,0,1.]
at=lambda t,p=0.:[np.sin(t)*np.cos(p),np.sin(t)*np.sin(p),np.cos(t)]
run([N,at(np.pi)],[1,1],"two, antipodal")
for t in (2.8,2.2,1.6,1.0,.5): run([N,at(t)],[1,1],f"two, angle {t}")
run([N],[2],"one charge 2")
run([N,at(np.pi)],[3,-1],"3,-1 antipodal")
run([at(1.57,0),at(1.57,2.0944),at(1.57,4.1888),N],[1,1,1,-1],"triangle plus -1")
run([at(1.57,0),at(1.57,2.0944),at(1.57,4.1888),N,at(np.pi)],[2,2,2,-2,-2],"2,2,2,-2,-2")
run([N,at(.3),at(np.pi),at(2.84,1.)],[1,-1,1,1],"near dipole")
for j in range(6):
    k=rng.integers(1,4); P=rng.normal(size=(2+2*k,3)); run(P,[1]*(2+k)+[-1]*k,f"random {2+k} plus, {k} minus")
