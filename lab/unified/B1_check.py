"""Numeric checks of the explicit examples in NOTE.md. Random samples only; not a proof."""
import numpy as np
rng=np.random.default_rng(1); N=20000
tau=2*np.pi
# 1 ellipses under scaling (Example 1)
y,y2=rng.random((2,N)); q=lambda y:2+np.cos(tau*y)
v=rng.normal(size=(2,N)); v*=rng.random(N)**.5/np.sqrt(q(y)*v[0]**2+v[1]**2)*.999999
c=np.minimum(1,np.sqrt(q(y)/q(y2)))
assert (q(y2)*(c*v[0])**2+(c*v[1])**2<1).all()
# 2 parabolas under translation, unbounded (Example 2)
x1=rng.uniform(-1,1,N); x2=q(y)*x1**2+rng.exponential(size=N)+1e-9
s=np.maximum(q(y2)-q(y),0); assert (x2+s>q(y2)*x1**2).all()
# 3 Heisenberg circle: group law (x,y,z)(u,v,w)=(x+u,y+v,z+w+(xv-yu)/2)
def mul(a,b): return np.array([a[0]+b[0],a[1]+b[1],a[2]+b[2]+(a[0]*b[1]-a[1]*b[0])/2])
def inv(a): return -a
def bb(p): return np.array([np.cos(p),np.sin(p),0*p])
def read(P):
    R=np.hypot(P[0],P[1]); return np.arctan2(P[1],P[0])-np.arcsin(2*P[2]/R)
p0,p1=rng.uniform(0,tau,(2,N)); r=.5*np.sqrt(rng.random(N)); t=rng.uniform(0,tau,N)
f=np.array([r*np.cos(t),r*np.sin(t),0*t]); P=mul(bb(p0),f)
d=lambda a,b:np.abs(np.exp(1j*a)-np.exp(1j*b)).max()
assert d(read(P),p0)<1e-7
assert d(read(mul(mul(bb(p1),inv(bb(p0))),P)),p1)<1e-7
# 4 annulus probe x=-h^2/3: common, legal, and separates radii (Theorem 6)
rho=rng.uniform(1,2,N); h=rng.uniform(1e-3,1.5,N); n=(rho-h*h/3)**2+h*h
assert ((n>1)&(n<4)).all()
# 5 tube over an immersed surface in SE(3)/O(2): rank of chart at zero section, figure-eight Klein bottle
def im(u,v,a=3.):
    w=a+np.cos(u/2)*np.sin(v)-np.sin(u/2)*np.sin(2*v)
    return np.array([w*np.cos(u),w*np.sin(u),np.sin(u/2)*np.sin(v)+np.cos(u/2)*np.sin(2*v)])
def frame(u,v,e=1e-5):
    a=(im(u+e,v)-im(u-e,v))/2/e; b=(im(u,v+e)-im(u,v-e))/2/e
    n=np.cross(a,b); m=np.linalg.norm(n); return a,b,n/m,m
mn=9
for u,v in rng.uniform(0,tau,(3000,2)):
    a,b,n,m=frame(u,v); mn=min(mn,m)
    # quotient R^3+T RP^2; columns: surface tangents, normal shift, tilts (tilts span second block)
    assert abs(np.linalg.det(np.c_[a,b,n]))>1e-3
print("immersion min area",mn)
# self-intersection v=0,pi at same u: normals must differ as lines
print("double curve max |n.n'|",max(abs(frame(u,0.)[2]@frame(u,np.pi)[2]) for u in np.linspace(0,tau,2001)))
assert max(np.abs(im(u,0.)-im(u,np.pi)).max() for u in np.linspace(0,tau,50))<1e-9
print("all checks passed")
