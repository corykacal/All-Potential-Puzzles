# Descent over repeatable programs on a square grid, two test directions. Exploratory, floating point.
# minimise finite energy over sections phi on (Z/N)^2 for generator v, two directions g1,g2 with free-length weights
import numpy as np, sys
from scipy.optimize import minimize, linprog
v=np.array([2,3,4]);D=29
b1=np.array([0,0,1]);b2=np.array([1,1,0])
def setup(N,dirs):
    out=[]
    for (i,j) in dirs:
        w=i*b1+j*b2; c0=(w@v)/D; z=w-c0*v
        out.append((i,j,np.linalg.norm(z)/N,c0/N))
    return out
def energy(phi,N,dirs,mu,grad=False):
    E=0;G=np.zeros_like(phi)
    for (i,j,l,c0),m in zip(dirs,mu):
        d=np.roll(phi,(-i,-j),(0,1))-phi+c0
        d-=np.round(d)
        s=np.sqrt(l*l+D*d*d)
        E+=m*(s/l).mean()
        g=m*D*d/s/l/N**2
        G+=np.roll(g,(i,j),(0,1))-g
    return E,G
def lin(N,dirs,p,q):
    x=np.arange(N)/N
    return p*x[:,None]+q*x[None,:]
def linvals(N,dirs):
    R={}
    for p in range(-4,5):
        for q in range(-4,5):
            R[p,q]=[np.sqrt(1+D*((p*i+q*j)/N+c0)**2/l**2) for (i,j,l,c0) in dirs]
    return R
def game(N,dirs):
    R=linvals(N,dirs);K=list(R);C=np.array([R[k] for k in K]) # player picks row min
    n=C.shape[1]
    r=linprog(np.r_[np.zeros(n),-1],A_ub=np.c_[-C,np.ones(len(K))],b_ub=np.zeros(len(K)),A_eq=[np.r_[np.ones(n),0]],b_eq=[1],bounds=[(0,None)]*n+[(None,None)])
    act=[(k,p) for k,p in zip(K,-r.ineqlin.marginals) if p>1e-9]
    return r.x[:n],-r.fun,act
if __name__=='__main__':
    N=int(sys.argv[1]); dd=eval(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3]))
    dirs=setup(N,dd); mu,val,act=game(N,dirs); print('mu',mu,'linear game',val,act)
    f=lambda x:(lambda e:(e[0],e[1].ravel()))(energy(x.reshape(N,N),N,dirs,mu))
    acts=[k for k,_ in act]
    X,Y=np.meshgrid(np.arange(N)/N,np.arange(N)/N,indexing='ij')
    res=[]
    for t in range(int(sys.argv[4])):
        kind=t%4
        if kind==0: p0=rng.random((N,N))
        elif kind==1: # smooth random circle map with vortices
            z=sum((rng.normal()+1j*rng.normal())*np.exp(2j*np.pi*(a*X+b*Y))/(1+a*a+b*b) for a in range(-3,4) for b in range(-3,4)); p0=np.angle(z)/2/np.pi
        elif kind==2: # patch in linear
            k1=acts[rng.integers(len(acts))];k2=acts[rng.integers(len(acts))]
            a,b=rng.integers(-2,3,2); mask=np.cos(2*np.pi*(a*X+b*Y+rng.random()))>rng.uniform(-.9,.9)
            p0=np.where(mask,lin(N,dirs,*k1),lin(N,dirs,*k2)+rng.random())
        else: 
            k=(rng.integers(-2,3),rng.integers(-2,3)); k1=acts[rng.integers(len(acts))]
            r2=(X-.5)**2+(Y-.5)**2; p0=np.where(r2<rng.uniform(.01,.2),lin(N,dirs,*k),lin(N,dirs,*k1)+rng.random())
        r=minimize(f,p0.ravel(),jac=True,method='L-BFGS-B',options=dict(maxiter=3000,maxfun=4000))
        res.append((r.fun,kind)); 
    res.sort(); print([ (round(a,5),k) for a,k in res[:12]], res[-1])
