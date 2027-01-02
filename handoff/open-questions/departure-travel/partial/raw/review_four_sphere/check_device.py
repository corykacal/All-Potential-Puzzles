"""Independent test of Step 4 with a stable identification h that is NOT the identity.
Own code, no import from tip_push.py. Link = round S^4, controls P_c(x)=(x+c)/|x+c|."""
import numpy as np
rng=np.random.default_rng(7)
Q=np.linalg.qr(np.c_[np.ones(6),rng.normal(size=(6,5))])[0][:,1:]   # sum-zero basis
def rd(x):  v=Q.T@(x-1/6); return v/np.linalg.norm(v)
def sx(v):
    y=Q@v; y=y-y.min(); return y/y.sum()
def par(x):
    o=np.argsort(-x,kind="stable"); l=np.append(x[o],0.)
    a=np.zeros(6); b=np.zeros(6)
    for k in range(1,6):
        (a if k<=3 else b)[o[:k]]+=l[k-1]-l[k]
    return b.sum(),a,b
def sets(v,f):
    x=sx(v); s,a,b=par(x)
    if s<1e-15 or s>1-1e-15: return v
    t=f(s); return rd(a*(1-t)/(1-s)+b*t/s)
def psi(r,v):  return sets(v,lambda s: s/r if s<=.5 else 1/(2*r)+(2*s-1)*(1-1/(2*r)))
def psii(r,v): return sets(v,lambda t: t*r if t<=1/(2*r) else .5+.5*(t-1/(2*r))/(1-1/(2*r)))
def qinv(v):   return sets(v,lambda s:(1+s)/2)
# h supported over a cap W about the centre p of a triangle (a point of the 2-skeleton)
p=rd(np.array([1,1,1,0,0,0])/3); RW=.22
F=np.linalg.qr(np.c_[p,rng.normal(size=(5,4))])[0]; F[:,0]=p
def bump(u): return max(0.,1-np.arccos(np.clip(u@p,-1,1))/RW)
def rot(u,ang):
    z=F.T@u; c,s=np.cos(ang),np.sin(ang)
    z1,z2=z[1],z[2]; z3,z4=z[3],z[4]
    return F@np.array([z[0],c*z1-s*z2,s*z1+c*z2,c*z3+s*z4,-s*z3+c*z4])
def n(w): return w/max(1.,np.linalg.norm(w))
G1=np.array([3.,-2.]); G2=np.array([-1.,4.])
def avec(u): z=F.T@u; return bump(u)*np.array([.9*np.cos(5*z[1]),.9*np.sin(5*z[1])])*.95
def mv(a,w): r=np.linalg.norm(w); return w if r>=1 else w+(1-r)*a
def mvi(a,w):
    if np.linalg.norm(w)>=1: return w
    lo,hi=0.,1.
    for _ in range(80):
        m=(lo+hi)/2
        if np.linalg.norm(w-(1-m)*a)>m: lo=m
        else: hi=m
    return w-(1-hi)*a
def h(u,w):
    u=rot(u,bump(u)*(1+n(w)@G1)); w=mv(avec(u),w); u=rot(u,bump(u)*(n(w)@G2)); return u,w
def hi(u,w):
    u=rot(u,-bump(u)*(n(w)@G2)); w=mvi(avec(u),w); u=rot(u,-bump(u)*(1+n(w)@G1)); return u,w
def delta(u,w):
    x,y=h(u,w); return psi(max(1.,np.linalg.norm(w)),x),y
def deltai(x,y): return hi(psii(max(1.,np.linalg.norm(y)),x),y)
b=.2
def P(c,x): z=x+c; return z/np.linalg.norm(z)
def Pi(c,y):
    k=y@c; return y*(k+np.sqrt(k*k+1-c@c))-c
def kappa(c0,x,y): return np.linalg.norm(x+c0)*y-x      # y+tau*nu(y)-x with nu(y)=y, 1+tau=|x+c0|
def R(v,w,c):
    r=np.linalg.norm(v); return r,P(c,delta(v/r,w/r)[0])
def triv(v,w,c):
    r=np.linalg.norm(v); x,y=delta(v/r,w/r); return r,P(c,x),r*y,c
def trivi(r,th,y,c):
    u,w=deltai(Pi(c,th),y/r); return r*u,r*w,c
def sph(k): z=rng.normal(size=k); return z/np.linalg.norm(z)
def ball(k): return sph(k)*rng.random()**(1/k)
# A really misses W
mx=max(par(sx(F@np.r_[np.cos(a),np.sin(a)*sph(4)]))[0] for a in rng.random(20000)*RW)
print("largest s on W",round(mx,3)); assert mx<.5
# h: identity over A, norm rule, round trip
e1=e2=e3=0
moved=0
for _ in range(6000):
    near=rng.random()<.6
    u=F@np.r_[(a:=rng.random()*RW)*0+np.cos(a),np.sin(a)*sph(4)] if near else sph(5)
    w=ball(2)*rng.choice([1,1,3,50])
    x,y=h(u,w); u2,w2=hi(x,y); e1=max(e1,np.abs(u2-u).max(),np.abs(w2-w).max())
    nw,ny=np.linalg.norm(w),np.linalg.norm(y)
    assert abs(nw-ny)<1e-12 if nw>=1 else ny<=1+1e-12
    moved=max(moved,np.linalg.norm(y-w),np.linalg.norm(x-u))
    r=rng.random()**3*.999+1e-3; ww=ball(2); c=ball(5)*b
    t=triv(r*u,ww,c); assert np.linalg.norm(t[2])<=1+1e-12
    v2,w3,_=trivi(*t); e2=max(e2,np.abs(v2-r*u).max(),np.abs(w3-ww).max())
    th=u; us,ws=hi(th,np.zeros(2)); assert np.linalg.norm(ws)<1
    rr,tt=R(r*us,r*ws,np.zeros(5)); e3=max(e3,abs(rr-r),np.abs(tt-th).max())
print(f"h moves points by up to {moved:.2f}; round trip {e1:.1e}; trivialization {e2:.1e}; section {e3:.1e}")
# whole clock: tip at time 0 and at time 1, different references, tour of wild targets near both ends
def nodes(N):
    L=[]
    for j in range(N):
        k=int(rng.integers(1,5)); x=np.zeros(6); x[rng.permutation(6)[:k]]=rng.dirichlet(np.ones(k)); L.append(x)
    return L
def surf(y): y=y-y.min(); return y/y.sum()
def tour(L,t):
    j=int(np.floor(-np.log2(t))); lo,hi_=2.**(-j-1),2.**(-j); a=(t-lo)/(hi_-lo)
    return rd(surf((1-a)*L[j+1]+a*L[j]))
def tiplift(L,Ls,t,w0,c0,e):
    rho=t; nw=np.linalg.norm(w0)
    w=w0 if nw>0 else np.sqrt(rho)*e
    s=np.linalg.norm(w)/rho; assert s>=1
    mu=min(1.,MU*(rho+1/s)); cb=(1-mu)*c0
    yp=Pi(cb,tour(Ls,t)); u=qinv(yp); x,_=delta(u,w/rho)
    c=kappa(cb,x,tour(L,t))
    assert np.linalg.norm(c)<=b+1e-12,(np.linalg.norm(c),mu,t)
    assert np.linalg.norm(w)<=1+1e-12 and np.linalg.norm(w-w0)<=np.sqrt(rho)+1e-12
    assert np.linalg.norm(c-c0)<=2*b*mu+1e-12
    return rho*u,w,c,np.linalg.norm(c-c0)
MU=12.; worst=0; tail=0; bad=0
for trial in range(12):
    w0=[np.zeros(2),sph(2),.3*sph(2)][trial%3]; c0=sph(5)*b*(1 if trial%2 else .5); e=sph(2)
    L=nodes(50); Ls=[x+2.**-j*.05*rng.normal(size=6) for j,x in enumerate(L)]
    for t in np.exp(np.linspace(np.log(2.**-44),np.log(.02 if trial%3 else .005),1500)):
        v,w,c,d=tiplift(L,Ls,t,w0,c0,e); r,th=R(v,w,c)
        worst=max(worst,abs(r-t)/t,np.abs(th-tour(L,t)).max())
        if t<2.**-40: tail=max(tail,d)
print(f"tip lifts, references also on the boundary of E: reading error {worst:.1e}, control distance at 2^-40 {tail:.1e}")
# change of reference on a compact middle piece with the convex fibre
err=0
for _ in range(300):
    a0=(rng.random()*.9+.05)*sph(5); z0=(a0,ball(2),b*ball(5)); z1=((rng.random()*.9+.05)*sph(5),ball(2),b*ball(5))
    q0,q1=triv(*z0),triv(*z1)
    for k in np.linspace(0,1,9):
        r=(1-k)*q0[0]+k*q1[0]; th=(1-k)*q0[1]+k*q1[1]+.3*np.sin(np.pi*k)*sph(5); th/=np.linalg.norm(th)
        if k in(0,1): th=[q0,q1][int(k)][1]
        z=trivi(r,th,(1-k)*q0[2]+k*q1[2],(1-k)*q0[3]+k*q1[3])
        assert np.linalg.norm(z[1])<=1+1e-9
        rr,tt=R(*z); err=max(err,abs(rr-r),np.abs(tt-th).max())
        if k in(0,1): err=max(err,np.abs(np.r_[z[0]-[z0,z1][int(k)][0],z[1]-[z0,z1][int(k)][1]]).max())
print(f"joins with both ends prescribed: {err:.1e}")
for m in (13,14): print(m,3*m-1+-(-m*(m+1)//6))
