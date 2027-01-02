import numpy as np, itertools, sys
from scipy.optimize import minimize
h=1.40; st=0.30
src=open('direct.py').read().split("def solve")[0]; exec(src)
def unpack(x): return x[:6].reshape(3,2),x[6:12].reshape(3,2),x[12:15],x[15]
def solve(tri,n=10,seed=0,hh=None):
    rng=np.random.default_rng(seed)
    Ms=[p[0] for p in tri]; ds=[p[1] for p in tri]; best=-9;bx=None; cen=np.mean(Ms,axis=0)
    def cons(x):
        t,e,g,mu=unpack(x); c=[]
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            N=Ms[i]+g[i]*ds[i]; F=Ms[i]-st*ds[i]
            for z in (t[i],e[j],e[k]):
                for w in (Ms[i],N): c.append(2-mu-np.linalg.norm(z-w))
            for a,b in ((t[j],e[i]),(e[i],t[k])):
                for s in np.linspace(0,1,5): c.append(np.linalg.norm(a+(b-a)*s-N)-2-mu)
            for z in (t[i],t[j],t[k],e[j],e[k]): c.append(np.linalg.norm(z-F)-2-mu)
            c.append(g[i]); c.append(0.6-g[i])
            c.append(np.linalg.norm(N-Ms[j]-g[j]*ds[j])-2-mu)
        return np.array(c)
    for _ in range(n):
        x0=np.concatenate([np.tile(cen,3)+rng.normal(0,.6,6),np.tile(cen,3)+rng.normal(0,.6,6),rng.uniform(0,.3,3),[-.5]])
        try:r=minimize(lambda x:-x[15],x0,jac=lambda x:np.eye(16)[15]*-1,constraints={'type':'ineq','fun':cons},method='SLSQP',options={'maxiter':200})
        except Exception: continue
        if cons(r.x).min()>-1e-6 and r.x[15]>best: best=r.x[15];bx=r.x
    return best,bx
if __name__=='__main__':
    res=[];p0=base[0]
    for p1,p2 in itertools.combinations(ports,2):
        ok=True
        for a,b in ((p0,p1),(p0,p2),(p1,p2)):
            d=np.linalg.norm(a[0]-b[0])
            if d<2.5 or d>5.2: ok=False
        if not ok: continue
        cen=(p0[0]+p1[0]+p2[0])/3
        m,x=solve((p0,p1,p2)); res.append((m,(p0,p1,p2),x))
    res.sort(key=lambda r:-r[0]); np.set_printoptions(precision=3,suppress=True)
    for m,tri,x in res[:10]:
        print(round(m,4),[ (p[0].tolist(),p[1].tolist()) for p in tri]); 
        if x is not None:
            t,e,g,mu=unpack(x);print('   t',t.round(3).tolist(),'e',e.round(3).tolist(),'g',g.round(3))
