# independent: modulus of openness of f. For poses p over y and y' at distance d, radius at which F_{y'} changes sign near p.
import numpy as np, math
rng=np.random.default_rng(1)
def s3():
    v=rng.normal(size=4); v/=np.linalg.norm(v); return complex(v[0],v[1]),complex(v[2],v[3])
def coef(z,w): return z[0],w[0],z[1]*w[1]-z[0]*w[0]
def F(c,s,t): return (c[0]*np.exp(1j*s)+c[1]*np.exp(1j*t)+c[2]*np.exp(1j*(s+t))).real
def pert(z,d):
    a=complex(*rng.normal(size=2)); a*=d/abs(a)
    u=(z[0]+a*z[1],z[1]-a.conjugate()*z[0]); n=math.hypot(abs(u[0]),abs(u[1])); return u[0]/n,u[1]/n
def monkey():
    a=1/math.sqrt(3); ph=np.exp(1j*rng.uniform(0,6)); z2=math.sqrt(2/3)*ph
    return (1j*a,z2),(1j*a,complex(-a*a,-a)/z2)
th=np.linspace(0,2*math.pi,721)
for base in ("random","monkey"):
  for d in (1e-2,1e-4,1e-6):
    worst=0
    for _ in range(300):
        if base=="random":
            z,w=s3(),s3(); c=coef(z,w)
            s=rng.uniform(0,6.3); tt=np.linspace(0,2*math.pi,400); v=F(c,s,tt)
            k=np.nonzero(v[:-1]*v[1:]<0)[0]
            if len(k)==0: continue
            lo,hi=tt[k[0]],tt[k[0]+1]
            for _ in range(60):
                m=(lo+hi)/2
                if F(c,s,m)*F(c,s,lo)>0: lo=m
                else: hi=m
            t=lo
        else:
            z,w=monkey(); z,w=pert(z,rng.uniform(0,3*d)),pert(w,rng.uniform(0,3*d)); c=coef(z,w)
            # nearest zero to the center
            s=t=0.
            for r in np.geomspace(1e-7,.5,200):
                v=F(c,r*np.cos(th),r*np.sin(th)); k=np.nonzero(v[:-1]*v[1:]<=0)[0]
                if len(k): s,t=r*np.cos(th[k[0]]),r*np.sin(th[k[0]]); break
        c2=coef(pert(z,d),pert(w,d))
        for r in np.geomspace(1e-9,2,400):
            v=F(c2,s+r*np.cos(th),t+r*np.sin(th))
            if v.min()<=0<=v.max(): worst=max(worst,r); break
        else: raise SystemExit("no zero near")
    print(base,d,"radius",worst,"radius/d^(1/3)",worst/d**(1/3))
