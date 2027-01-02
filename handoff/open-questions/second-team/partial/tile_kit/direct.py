# search: chamber coin directly blocked by three lattice coins
import numpy as np, itertools, sys
from scipy.optimize import minimize
h=1.40; st=0.30
rng=np.random.default_rng(1)
# ports: edge midpoint + inward direction; choose triples up to translation
edges=[]
for i in range(-2,3):
    for j in range(-2,3):
        edges.append((np.array([2*h*i,2*h*j]),'V'))      # wall at midpoint, moves in x  (relative origin = a vertical-side midpoint)
        edges.append((np.array([2*h*i+h,2*h*j+h]),'H'))  # moves in y
ports=[]
for M,t in edges:
    for s in (1,-1):
        d=np.array([s,0.]) if t=='V' else np.array([0.,s])
        ports.append((M,d))
base=[p for p in ports if np.allclose(p[0],0) ]
def solve(tri,n=6):
    Ms=[p[0] for p in tri]; ds=[p[1] for p in tri]
    best=-9;bx=None
    cen=np.mean(Ms,axis=0)
    def unpack(x):
        t=x[:6].reshape(3,2); e=x[6:12].reshape(3,2); O=x[12:14]; g=x[14:17]; via=x[17:23].reshape(3,2); mu=x[23]
        return t,e,O,g,via,mu
    def cons(x):
        t,e,O,g,via,mu=unpack(x); c=[]
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            N=Ms[i]+g[i]*ds[i]; F=Ms[i]-st*ds[i]
            for z in (t[i],e[j],e[k],O):   # e[j] = boundary point between zones i and k ; e[k] between i and j
                for w in (Ms[i],N): c.append(2-mu-np.linalg.norm(z-w))
            pts=[t[j],via[i],t[k]]
            for a,b in zip(pts,pts[1:]):
                for s in np.linspace(0,1,5): c.append(np.linalg.norm(a+(b-a)*s-N)-2-mu)
            c.append(np.linalg.norm(t[i]-F)-2-mu)
            c.append(np.linalg.norm(t[j]-F)-2-mu); c.append(np.linalg.norm(t[k]-F)-2-mu)
            c.append(g[i]); c.append(0.6-g[i])
        # mutual coins
        for i in range(3):
            j=(i+1)%3
            for w in (Ms[i]+g[i]*ds[i],):
                for v in (Ms[j]+g[j]*ds[j],): c.append(np.linalg.norm(w-v)-2-mu)
        return np.array(c)
    for _ in range(n):
        x0=np.concatenate([np.tile(cen,3)+rng.normal(0,.6,6),np.tile(cen,3)+rng.normal(0,.4,6),cen+rng.normal(0,.4,2),rng.uniform(0,.3,3),np.tile(cen,3)+rng.normal(0,.5,6),[-.5]])
        try:r=minimize(lambda x:-x[23],x0,jac=lambda x:np.eye(24)[23]*-1,constraints={'type':'ineq','fun':cons},method='SLSQP',options={'maxiter':150})
        except Exception: continue
        if cons(r.x).min()>-1e-6 and r.x[23]>best: best=r.x[23];bx=r.x
    return best,bx
seen=set();res=[]
for p0 in base[:1]:
    for p1,p2 in itertools.combinations(ports,2):
        ok=True
        for a,b in ((p0,p1),(p0,p2),(p1,p2)):
            d=np.linalg.norm(a[0]-b[0])
            if d<2.5 or d>4.8: ok=False
        if not ok: continue
        cen=(p0[0]+p1[0]+p2[0])/3
        if any(np.dot(cen-p[0],p[1])<0 for p in (p0,p1,p2)): continue
        m,x=solve((p0,p1,p2)); res.append((m,p0,p1,p2,x)); print(round(m,4),p0[0],p0[1],p1[0],p1[1],p2[0],p2[1],flush=True)
res.sort(key=lambda r:-r[0]); print(res[0])
