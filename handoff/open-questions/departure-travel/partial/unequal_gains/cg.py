# Adds torn hexagon programs to the linear program one at a time. Value 5.91628. Needs torn.py. Exploratory, floating point.
from torn import *
import sys
rng=np.random.default_rng(0)
U=dirs(1440)
lin=[c0+np.array(k) for k in itertools.product(range(-3,4),repeat=2)]
cols=[np.sqrt(1+D*(U@a)**2) for a in lin]; info=[('lin',tuple(np.round((a-c0)).astype(int))) for a in lin]
def lp():
    C=np.array(cols).T;k=C.shape[1]
    r=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[C,-np.ones(len(C))],b_ub=np.zeros(len(C)),A_eq=[np.r_[np.ones(k),0]],b_eq=[1],bounds=[(0,None)]*(k+1),method='highs')
    return r.fun,r.x[:k],-r.ineqlin.marginals
print(len(BAS))
for it in range(25):
    v,x,m=lp(); s=m>1e-9; Us=U[s];ms=m[s]
    best=(9,)
    for t in range(250):
        bas=BAS[rng.integers(len(BAS))]
        x0=np.r_[c0+rng.integers(-1,2,2)+rng.normal(size=2)*.5,rng.uniform(0,1)*bas[rng.integers(2)]*rng.choice([0,1])+rng.normal(size=2)*.1]
        if rng.random()<.4:
            bas=(np.array([1.,0]),np.array([-1.,1])); P=.448*rng.random(); x0=np.r_[P,P*17/12,rng.uniform(.2,.6),0]+rng.normal(size=4)*rng.choice([.003,.03])
        def F(z):
            if not valid(bas,z[2:]): return 50.
            return ms@cost(Us,z[:2],bas,z[2:])
        if F(x0)>=50: continue
        r=minimize(F,x0,method='Nelder-Mead',options=dict(maxiter=600,xatol=1e-7,fatol=1e-9))
        if best[0]==9 or r.fun<best[0]: best=(r.fun,r.x,bas)
    print(it,'LP',round(v,6),'support',[(info[i],round(x[i],4)) for i in range(len(x)) if x[i]>1e-6],'dirs',[(np.round(a/np.abs(a).max(),4).tolist(),round(b,3)) for a,b in zip(Us,ms)],'new',round(best[0],5),np.round(best[1],4),[b.tolist() for b in best[2]],flush=True)
    if best[0]>v-1e-5: break
    cols.append(cost(U,best[1][:2],best[2],best[1][2:])); info.append(('torn',it))
