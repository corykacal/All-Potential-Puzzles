# Energy of random charge configurations, see "Checks" in research/travel/frame_exact.md. Needs numpy, scipy.
import numpy as np
from scipy.special import ellipe
rng=np.random.default_rng(3); n=40000
i=np.arange(n)+.5; z=1-2*i/n; ph=np.pi*(1+5**.5)*i
X=np.c_[np.sqrt(1-z*z)*np.cos(ph),np.sqrt(1-z*z)*np.sin(ph),z]
def E(ps,ds):
    s=np.zeros_like(X)
    for p,d in zip(ps,ds):
        c=X@p; v=p-c[:,None]*X  # toward p, |v|=sin; flux magnitude (1+c)/sin for double charge
        s+=d/2*v*((1+c)/(1-c*c+1e-12))[:,None]
    r2=(s*s).sum(1); return np.mean(2/np.pi*np.sqrt(1+r2)*ellipe(r2/(1+r2)))
U=lambda k:(lambda a:a/np.linalg.norm(a,axis=1)[:,None])(rng.normal(size=(k,3)))
N=np.array([0,0,1.]);print(E([N,-N],[1,1]),E([N],[2]))
m=9
for t in range(1500):
    k=rng.integers(0,4); base=np.r_[[N],[-N] if t%2 else U(1)]
    eps=rng.choice([.03,.1,.3,1])
    ex=[];ds=[1,1]
    for _ in range(k):
        b=base[rng.integers(2)] if rng.random()<.7 else U(1)[0]
        for d in(1,-1):
            q=b+eps*rng.normal(size=3);ex.append(q/np.linalg.norm(q));ds.append(d)
    e=E(list(base)+ex,ds); m=min(m,e)
print("min over random configs",m)
