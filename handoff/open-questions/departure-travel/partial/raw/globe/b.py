import numpy as np
from a import w,F,W,A3
from math import *
from scipy.optimize import minimize,differential_evolution
T=np.linspace(0,pi/2,2001)
wt=np.array([w(t) for t in T[::10]]);wv=lambda t:np.interp(np.minimum(t,pi/2),T[::10],wt)
from scipy.interpolate import CubicSpline
Ft=np.array([F(t) for t in T]);Fv=lambda t:np.interp(np.minimum(t,pi/2),T,Ft)
# P(s): hemisphere with p at angle a from boundary
def P(s):
    a=s/2; t=(np.arange(4000)+.5)/4000*pi
    # x at distance t from p, x.N = cos t sin a + sin t cos a cos phi >0 ; fraction
    c=-np.cos(t)*sin(a)/(np.sin(t)*max(cos(a),1e-15)); fr=np.arccos(np.clip(c,-1,1))/pi
    return 2*np.sum(Fv(t)*fr*2*pi*np.sin(t))*pi/4000
S=np.linspace(0,pi,201);Pt=np.array([P(s) for s in S]);print(Pt[0]/4/pi,Pt[-1]/4/pi)
Pv=lambda s:(np.interp(s,S,Pt)-W)/2/pi
print([(round(s,2),round(float(Pv(s)),4)) for s in S[::20]])
d0=(W-A3)/2/pi
def bounds(r,x):
    o=np.argsort(r); r=np.array(r)[o]; x=np.array(x)[o]; v=wv(r)
    A=np.dot(x,v)-d0; out=[A]
    for j in range(3):
        k,l=[i for i in range(3) if i!=j]
        lo=abs(r[l]-r[k]); hi=min(r[k]+r[l],2*pi-r[k]-r[l])
        s=np.linspace(lo,hi,60)
        Dl=np.maximum(v[l]-v[k],2*wv(s/2)-2*v[k])
        out.append(-(1-2*x[j])*v[j]+np.min(Pv(s)+x[l]*Dl))
    return out
def obj(z):
    r=z[:3]; x1=z[3]/2; lo=max(0,.5-x1); x2=lo+z[4]*(.5-lo); x=[x1,x2,1-x1-x2]
    return max(bounds(r,x))
if __name__=="__main__":
  for sd in range(4):
    q=differential_evolution(obj,[(0,pi)]*3+[(0,1)]*2,seed=sd,popsize=30,maxiter=300,tol=1e-9)
    z=q.x;x1=z[3]/2;lo=max(0,.5-x1);x2=lo+z[4]*(.5-lo)
    print(q.fun,z[:3],x1,x2,1-x1-x2,bounds(z[:3],[x1,x2,1-x1-x2]))
