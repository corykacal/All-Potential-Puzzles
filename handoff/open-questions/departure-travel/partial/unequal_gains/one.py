# Optimizes a single torn hexagon together with three integer rules. Needs torn.py. Exploratory, floating point.
from torn import *
U=dirs(6000)
bas=(np.array([-1.,1]),np.array([1.,0]))   # la=g-w, lb=w
ks=[(0,0),(0,1),(-1,-1)]
L=[np.sqrt(1+D*(U@(c0+np.array(a)))**2) for a in ks]
def val(z,ret=False):
    if not valid(bas,z[2:]): return 9
    C=np.array(L+[cost(U,z[:2],bas,z[2:])]).T;n=4
    r=linprog(np.r_[np.zeros(n),1],A_ub=np.c_[C,-np.ones(len(C))],b_ub=np.zeros(len(C)),A_eq=[np.r_[np.ones(n),0]],b_eq=[1],bounds=[(0,None)]*(n+1),method='highs')
    return (r.fun,r.x) if ret else r.fun
z0=np.array([.13,.172,.42,.006])
r=minimize(val,z0,method='Nelder-Mead',options=dict(maxiter=70,initial_simplex=z0+np.vstack([np.zeros(4),np.diag([.01,.01,.03,.005])])))
print(r.fun,r.x,val(r.x,True)[1])
for z in ([.13,.17,.42,0.],[.13,.17,.42,.01],[.13,.17,.4,0.],[.135,.175,.41,.005],[1/8,1/6,.4,0],[2/15,7/40,2/5,0]): print(z,val(np.array(z),True))
