# does the comb turn at (almost) gap zero? n=1
from ub import *
from scipy.optimize import minimize
b=UB(1,[(0,),(1,)]); g=1e-3; w=World(b,g); ref=w.b[1].ref
def q(u,th,s,pl=1,v=1):
    q=np.zeros((3,6)); q[0,0]=pl; q[1,0]=2*v+u[0]; q[1,1]=u[1]; q[1,5]=th; q[2,1]=-2; q[2,2]=s; return q
print('straight',w.clear(q([0,0],0,1)))
for th in (.01,.03,.1,.2,.3,.4,-.03):
    best=(-9,)
    c0=ref-np.array([.5,-2,0]) # turn about the near end
    for dx in np.linspace(-.5,1.5,41):
        for e in np.linspace(0,.4,41):
            c=w.clear(q([dx,e],th,1)); 
            if c>best[0]: best=(c,dx,e)
    r=minimize(lambda u:-w.clear(q(u,th,1)),best[1:],method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-7,maxiter=300))
    print(th,-r.fun,r.x,flush=True)
