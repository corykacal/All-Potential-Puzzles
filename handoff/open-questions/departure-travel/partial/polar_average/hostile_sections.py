# Hostile numerical tests of research/travel/polar_average.md. Needs numpy, about 40 seconds.
# Part 1: for random circles of radius 1e-4 to 1 and irregular points, the sum over one lap of
#   theta_z(s(x_i), s(x_{i+1})) for discontinuous choices s. Result: never below pi.
# Part 2: mean column speed of random smooth, glued and wild sections at small distance.
#   Bound 15 pi/64 = 0.73631. Results: polar 0.7371(5), smooth at least 0.848, glued at least
#   0.800, wild 78.7 at distance 0.02.
import numpy as np
rng=np.random.default_rng(3)
def mul(p,q):
    a,b,c,d=np.moveaxis(p,-1,0);e,f,g,h=np.moveaxis(q,-1,0)
    return np.stack([a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e],-1)
def bar(q): return q*np.array([1,-1,-1,-1.])
def nrm(a): return a/np.linalg.norm(a,axis=-1,keepdims=True)
def over(x):
    a=np.sqrt((1+x[...,:1])/2); return np.concatenate([a,0*a,0*a,0*a,x[...,1:]/(2*a)],-1)
def pair(v,w): return mul(bar(v[...,:4]),w[...,:4])+mul(bar(v[...,4:]),w[...,4:])
def scale(v,q): return np.concatenate([mul(v[...,:4],q),mul(v[...,4:],q)],-1)
def proj(x,f): # project vector field f (8) on line of x
    e=over(x); return scale(e,pair(e,f))
def ang(a,b):
    a=nrm(a);b=nrm(b); return 2*np.arctan2(np.linalg.norm(a-b,axis=-1),np.linalg.norm(a+b,axis=-1))
def rs(n,d): return nrm(rng.normal(size=(n,d)))
# 1. any function s of the point, wild: hashed unit quaternion phases; steps computed only through centres z on the circle
def wild(x,salt):
    # deterministic but everywhere discontinuous phase
    h=np.abs(np.sin(x@np.array([12.9898,78.233,37.719,4.581,91.17])*1e6+salt))*1e4%1
    k=nrm(np.stack([np.sin(7e3*h+i)+0.3*i*np.cos(3e4*h*(i+1)) for i in range(4)],-1))
    return scale(over(x),k)
worst=9;
for trial in range(4000):
    r=10**rng.uniform(-4,0); r=min(r,1.0)
    A=np.linalg.qr(rng.normal(size=(5,5)))[0]; c=A[0]*np.sqrt(1-r*r); n=int(rng.integers(3,9))
    t=np.sort(rng.uniform(0,2*np.pi,n)); 
    P=lambda t: c+r*(np.cos(t)[...,None]*A[1]+np.sin(t)[...,None]*A[2])
    x=P(t); mode=trial%3
    if mode==0: s=wild(x,trial)
    elif mode==1: s=nrm(proj(x,rs(1,8).repeat(n,0)))   # smooth polar
    else: # constant on arcs: two different poles
        f=rs(2,8)[(np.arange(n)>n//2).astype(int)]; s=nrm(proj(x,f))
    tn=np.roll(t,-1).copy(); tn[-1]+=2*np.pi
    # centre z: random point of the circle off the short step arc
    u=rng.uniform(.05,.95,n); z=P(tn+u*(2*np.pi-(tn-t)))
    v=over(-z)
    tot=ang(pair(v,s),pair(v,np.roll(s,-1,0))).sum()
    worst=min(worst,tot)
print("min over circles of sum of steps / pi:",worst/np.pi)
# 2. mean column speed at h->0 for adversarial random sections, target 15pi/64
T=15*np.pi/64
def mean(sec,h,n=400000):
    x=rs(n,5); e=rng.normal(size=(n,5)); e-= (e*x).sum(1,keepdims=True)*x; e=nrm(e)
    a=ang(sec(x),sec(np.cos(h)*x+np.sin(h)*e))/h
    return a.mean(),a.std()/n**.5
print("target",T)
w0=rs(1,8)
print("polar",mean(lambda x:nrm(proj(x,np.repeat(w0,len(x),0))),1e-4))
res=[]
for tr in range(25):
    amp=10**rng.uniform(-1,1); M=rng.normal(size=(8,5))*amp; Q=rng.normal(size=(8,5,5))*amp*(tr%2)
    res.append(mean(lambda x:nrm(proj(x,w0+x@M.T+np.einsum('ni,nj,kij->nk',x,x,Q))),1e-4,60000)[0])
print("smooth random sections min, sorted",np.sort(res)[:5])
res=[]
for tr in range(25):
    k=int(rng.integers(2,5)); D=rs(k,5); W=rs(k,8) if tr%2 else nrm(w0+rng.normal(size=(k,8))*.1)
    g=lambda x: nrm(proj(x,W[np.argmax(x@D.T,1)]))
    # jump part needs larger h
    res.append(mean(g,0.02,200000)[0])
print("piecewise polar with jumps",np.sort(res)[:5])
g=lambda x: wild(x,0); print("wild",mean(g,0.02))
