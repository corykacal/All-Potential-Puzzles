# Adds torn strip programs to the linear program one at a time. Value 5.91615 with four strips. Needs strip.py. Exploratory, floating point.
from strip import *
import sys,pickle
k=int(sys.argv[1]);IT=int(sys.argv[2]);rng=np.random.default_rng(int(sys.argv[3]))
U=dirs(1440)
ks=[(0,0),(0,1),(-1,-1),(0,-1),(0,2),(-1,0),(-1,1),(1,0),(1,1)]
cols=[np.sqrt(1+D*(U@(c0+np.array(a)))**2) for a in ks]; info=[('lin',a) for a in ks]
def lp():
    C=np.array(cols).T;n=C.shape[1]
    r=linprog(np.r_[np.zeros(n),1],A_ub=np.c_[C,-np.ones(len(C))],b_ub=np.zeros(len(C)),A_eq=[np.r_[np.ones(n),0]],b_eq=[1],bounds=[(0,None)]*(n+1),method='highs')
    return r.fun,r.x[:n],-r.ineqlin.marginals
def start():
    z=rng.uniform(.3,1); P=CW*(1-z); x=np.linspace(0,1,k+1); s=P*x
    return np.r_[-17/12+rng.normal()*.01,np.zeros(k)+rng.normal(size=k)*.2,s+rng.normal(size=k+1)*.01,s+rng.normal(size=k+1)*.01]
prev=[]
for it in range(IT):
    v,x,m=lp();s=m>1e-9;Us,ms=U[s],m[s]
    F=lambda z:float(ms@stripcost(Us,*unpack(z,k)))
    best=None
    for z0 in [start() for _ in range(6)]+prev[-2:]:
        r=minimize(F,z0,method='BFGS',options=dict(maxiter=150));r=minimize(F,r.x+1e-4*rng.normal(size=len(z0)),method='BFGS',options=dict(maxiter=150))
        if best is None or r.fun<best.fun: best=r
    print(it,'LP',round(v,6),'new',round(best.fun,5),flush=True)
    if best.fun>v-2e-5: break
    prev.append(best.x);cols.append(stripcost(U,*unpack(best.x,k)));info.append(('strip',best.x))
v,x,m=lp();print(v,[(info[i][0],info[i][1] if info[i][0]=='lin' else i,round(x[i],4)) for i in range(len(x)) if x[i]>1e-6]);print([(np.round(a/a[0],4)[1],round(b,3)) for a,b in zip(U,m) if b>1e-6])
pickle.dump((info,x,v),open('cg2_%d.pkl'%k,'wb'))
