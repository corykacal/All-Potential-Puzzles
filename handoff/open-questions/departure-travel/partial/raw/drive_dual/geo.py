import numpy as np, itertools, math
from scipy.optimize import linprog
def lattice(v):
    """basis of visible lattice: lifts W,G in Z^3 with v completing to Z^3; returns reduced basis data"""
    v=np.array(v);D=int(v@v)
    # integer vectors up to size 3 projected; find shortest two projections generating
    R=max(abs(v))+1 if max(abs(v))<9 else 9
    L=[]
    for a in itertools.product(range(-3,4),repeat=3):
        a=np.array(a);
        if not a.any(): continue
        c=(a@v)/D; q=a@a-(a@v)**2/D
        if q<1e-12: continue
        L.append((round(q,10),tuple(a)))
    L.sort(key=lambda t:(t[0],sum(abs(x) for x in t[1]),t[1]))
    W=np.array(L[0][1])
    for q,a in L:
        a=np.array(a)
        if abs(round(np.linalg.det(np.array([W,a,v]).astype(float))))==1: G=a;break
    return v,D,W,G
class Geo:
    def __init__(s,v):
        s.v,s.D,s.W,s.G=lattice(v);D=s.D
        s.c=np.array([s.W@s.v/D,s.G@s.v/D])
        P=np.array([s.W-s.c[0]*s.v,s.G-s.c[1]*s.v]); s.Q=P@P.T   # gram
        s.K=[(k,l) for k in range(-9,10) for l in range(-9,10)]
    def norm(s,u): return np.sqrt(np.einsum('...i,ij,...j',u,s.Q,u))
    def cost(s,k,u): # ratio of linear section k in direction u (coords in W,G)
        u=np.asarray(u,float);return np.sqrt(1+s.D*((s.c+np.array(k))@np.moveaxis(u,-1,0))**2/s.norm(u)**2)
    def straight(s,R=40):
        best=(0,)
        for a in range(0,R):
            for b in range(-R,R+1):
                if math.gcd(a,b)!=1: continue
                u=np.array([a,b]);x=s.c@u;x-=round(x)
                r=math.sqrt(1+s.D*x*x/(u@s.Q@u))
                if r>best[0]+1e-12: best=(r,(a,b))
        return best
    def lp(s,n=2000):
        # directions parametrised orthonormally
        C=np.linalg.cholesky(s.Q)  # Q=C C^T ; u coords -> C^T u
        th=np.linspace(0,np.pi,n,endpoint=False)
        K=sorted(s.K,key=lambda k:(s.c+k)@np.linalg.solve(s.Q,(s.c+k)))[:50]
        for it in range(6):
            U=np.linalg.solve(C.T,np.array([np.cos(th),np.sin(th)])).T
            M=np.array([s.cost(k,U) for k in K]).T
            r=linprog(np.r_[np.zeros(len(K)),1],A_ub=np.c_[M,-np.ones(len(th))],b_ub=np.zeros(len(th)),A_eq=[np.r_[np.ones(len(K)),0]],b_eq=[1],bounds=[(0,None)]*(len(K)+1),method='highs')
            mu=-r.ineqlin.marginals; sup=th[mu>1e-7]
            w=np.pi/n/10**it*2
            # also local maxima
            val=M@r.x[:-1]; 
            th=np.unique(np.concatenate([np.linspace(0,np.pi,n,endpoint=False)]+[t+np.linspace(-w,w,101) for t in sup]))
            
        out=[(tuple(u),m) for u,m in zip(U,mu) if m>1e-7]
        # merge
        mer=[]
        for u,m in out:
            for q in mer:
                if abs(q[0][0]*u[1]-q[0][1]*u[0])/s.norm(np.array(u))/s.norm(np.array(q[0]))*math.sqrt(np.linalg.det(s.Q))<1e-3: q[1]+=m;break
            else: mer.append([u,m])
        return r.fun,[(k,p) for k,p in zip(K,r.x) if p>1e-7],mer
if __name__=='__main__':
    import sys,warnings;warnings.filterwarnings('ignore')
    M=int(sys.argv[1])
    for c in range(3,M+1):
        for b in range(2,c):
            for a in range(1,b):
                if math.gcd(math.gcd(a,b),c)!=1: continue
                g=Geo((a,b,c));st=g.straight();lp=g.lp()
                flag='' if lp[0]<st[0]+1e-5 else 'GAP %.4f'%(lp[0]/st[0]-1)
                print((a,b,c),g.D,'straight %.5f'%st[0],st[1],'LP %.5f'%lp[0],[(k,round(p,4)) for k,p in lp[1]],[((round(float(u[1]/u[0]),4) if abs(u[0])>1e-9 else 'inf'),round(m,4)) for u,m in lp[2]],flag,flush=True)
