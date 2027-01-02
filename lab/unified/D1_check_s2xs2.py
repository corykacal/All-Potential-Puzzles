"""Finite numerical illustration of Theorem 1 (cone on S^2 x S^2). Not a proof.
Pose (a1,a2,w): a_i in SO(3), w=r*u in R^5, u in the upper half of S^4 = D^2 x D^2.
Reading (a1 q(z1), a2 q(z2), r), q: D^2 -> S^2 collapsing the boundary circle to the south pole.
Starting at the tip at prescribed (a1*,a2*), follow a direction path making a full tour (through the
bad point) in every dyadic time interval [2^-j-1,2^-j], radius r(t)=t."""
import numpy as np
rng=np.random.default_rng(1)
def q(z):
    p=np.hypot(*z); 
    if p<1e-15: return np.array([0,0,1.])
    f=np.pi*min(p,1); return np.array([np.sin(f)*z[0]/p,np.sin(f)*z[1]/p,np.cos(f)])
def qinv(x,phase):
    s=np.hypot(x[0],x[1]); f=np.arctan2(s,x[2])
    if s<1e-12: return np.array([0.,0.]) if x[2]>0 else np.array([np.cos(phase),np.sin(phase)])
    return f/np.pi*x[:2]/s
def rot(x,y):            # minimal rotation x->y, continuous near the diagonal
    v=np.cross(x,y); c=x@y; K=np.array([[0,-v[2],v[1]],[v[2],0,-v[0]],[-v[1],v[0],0]])
    return np.eye(3)+K+K@K/(1+c)
def arc(z,w,m):
    """path in D^2 from z to w staying over a small ball: straight, or via the boundary circle near the bad point"""
    if min(np.hypot(*z),np.hypot(*w))<0.8: return [z+(w-z)*k/m for k in range(m+1)]
    a,b=np.arctan2(z[1],z[0]),np.arctan2(w[1],w[0]); d=(b-a+np.pi)%(2*np.pi)-np.pi
    out=[]
    for k in range(m+1):
        s=3*k/m; pz,pw=np.hypot(*z),np.hypot(*w)
        if abs(d)<.05: p,h=pz+(pw-pz)*k/m,a+d*k/m
        elif s<=1: p,h=pz+(1-pz)*s,a
        elif s<=2: p,h=1,a+d*(s-1)
        else: p,h=1+(pw-1)*(s-2),b
        out.append(np.array([p*np.cos(h),p*np.sin(h)]))
    return out
def rand(): 
    Q,_=np.linalg.qr(rng.normal(size=(3,3))); return Q*np.sign(np.linalg.det(Q))
worstread=0; worstratio=0; J=5
for trial in range(2):
    astar=[rand(),rand()]
    tours=[]
    for i in range(2):
        bad=astar[i]@np.array([0,0,-1.]); e=np.cross(bad,rng.normal(size=3)); e/=np.linalg.norm(e); tours.append((bad,e))
    dev=[]
    for j in range(J):
        n=int(40*2**j)                      # nodes: error must shrink with the radius
        prev=[None,None]
        for k in range(n):
            T=[2.**-j*(1-.5*(k+x)/n) for x in np.linspace(0,1,13)]
            th=lambda i,t:(lambda g:np.cos(g)*tours[i][0]+np.sin(g)*tours[i][1])(2*np.pi*(i+1)*(2-t*2**j*2))
            for i in range(2):
                A=astar[i]
                z=qinv(A.T@th(i,T[0]),0) if prev[i] is None else prev[i]
                w=qinv(A.T@th(i,T[-1]),0); P=arc(z,w,12); prev[i]=w
                for t,zz in zip(T,P):
                    x=A@q(zz); y=th(i,t); b=rot(x,y); a=b@A
                    worstread=max(worstread,np.linalg.norm(a@q(zz)-y))
                    worstratio=max(worstratio,np.linalg.norm(a-A,2)/t)
                step=max(np.linalg.norm(u-v) for u,v in zip(P,P[1:]))
                assert step<1.01
print("max reading error",worstread,"; max |a(t)-a*|/t over",J,"dyadic levels",worstratio)
assert worstread<1e-12 and worstratio<2
