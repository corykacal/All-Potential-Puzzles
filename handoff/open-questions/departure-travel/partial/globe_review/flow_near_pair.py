# Same minimization as flow_minimum.py for two unit charges near antipodal position, with the singular part integrated exactly. About ten seconds.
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
    ctl=sum(abs(k)*(2/np.pi)*.5*(1+Y@p)/np.maximum(np.sqrt(np.maximum(1-(Y@p)**2,0)),1e-9) for p,k in zip(P,d)); shift=.5*sum(map(abs,d))-ctl.mean()
    def f(a):
        S=S0+np.tensordot(B,a,(1,0)); r=np.linalg.norm(S,axis=1); v,dv=Phi(r)
        G=(dv/np.maximum(r,1e-9))[:,None]*S
        return v.mean()+shift, np.einsum('ijk,ik->j',B,G)/n
    v0=f(np.zeros(K))[0]
    o=minimize(f,np.zeros(K),jac=True,method='L-BFGS-B',options=dict(maxiter=120))
    print(f"{name:42s} start {v0:.6f}  minimised {o.fun:.6f}  minus V {o.fun-V:+.6f}",flush=True)

N=[0,0,1.]
at=lambda t,p=0.:[np.sin(t)*np.cos(p),np.sin(t)*np.sin(p),np.cos(t)]
for t in (np.pi,3.1,3.0,2.9,2.8,2.6,2.3): run([N,at(t)],[1,1],f"two, angle {t:.3f}")
