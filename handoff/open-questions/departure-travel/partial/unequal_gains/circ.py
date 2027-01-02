# The finite travel game on a cyclic group with two generators. Exploratory, floating point.
# finite game on group Z_{N1*M}: u2 generator 1, w generator s (w step 1/N1). levels M. direction u2 = (P w - N1 g) total after N1*M steps
import numpy as np,sys
from scipy.optimize import minimize
D=29;cw=13/29;cg=4/29
W=np.array([1.,1,2]);G=np.array([0.,0,1]);V=np.array([2.,3,4]);Wp=W-cw*V;Gp=G-cg*V
def setup(P,N1,M):
    n=N1*M; l1=np.linalg.norm(Wp)/N1; l2=np.linalg.norm(P*Wp-N1*Gp)/n
    # point t -> t*(P w - N1 g)/n ; after M steps: (P/N1) w - g ; w/N1 = t with t=M*j, P*j=1 mod N1
    j=pow(P,-1,N1); s=M*j
    # section offset: phi real, omega increments = dphi + offset where the lattice relation: M*j steps = (P j/N1) w - j g = w/N1 + integer lattice
    return n,s,l1,l2,cw/N1,(P*cw-N1*cg)/n
def energy(x,n,s,l1,l2,c1,c2,m2):
    d1=np.roll(x,-s)-x+c1; d1-=np.round(d1); d2=np.roll(x,-1)-x+c2; d2-=np.round(d2)
    a=np.sqrt(l1*l1+D*d1*d1);b=np.sqrt(l2*l2+D*d2*d2)
    g1=(1-m2)*D*d1/a/l1/n; g2=m2*D*d2/b/l2/n
    return (1-m2)*(a/l1).mean()+m2*(b/l2).mean(), np.roll(g1,s)-g1+np.roll(g2,1)-g2, d1,d2
def lin(st,m2):
    n=st[0];return min((energy(np.arange(n)*k/n,*st,m2)[0],k) for k in range(n))
def search(P,N1,M,m2,T,rng):
    st=setup(P,N1,M);n=st[0];best=(9e9,None);f=lambda x:energy(x,*st,m2)[:2]; L=lin(st,m2)
    vals=[]
    for t in range(T):
        x=rng.random(n) if t%2 else None
        if x is None:
            # patchwork of linear in random cluster
            ks=rng.integers(0,n,2); x=np.arange(n)*L[1]/n; 
            for _ in range(rng.integers(1,4)):
                i=np.arange(n);lev=i%M;k=rng.integers(0,n); c=rng.integers(0,n); w=rng.random()
                mask=((i-c)%n)<w*n if rng.random()<.5 else ((((i*pow(st[1]//M,-1,N1))%N1)-c)%N1<w*N1)&(((lev-c)%M)<rng.integers(1,M+1))
                x=np.where(mask,i*k/n+rng.random(),x)
        r=minimize(f,x,jac=True,method='L-BFGS-B',options=dict(maxiter=600)); vals.append(r.fun)
        if r.fun<best[0]: best=(r.fun,r.x)
    return L,best,np.sort(vals)
if __name__=='__main__':
    rng=np.random.default_rng(0);T=int(sys.argv[2])
    for (P,N1,M,m2) in eval(sys.argv[1]):
        L,b,v=search(P,N1,M,m2,T,rng); print(P,N1,M,m2,'lin',L,'min',round(b[0],5),'nonlin',[round(a,4) for a in v if a<L[0]+.2 and abs(a-L[0])>1e-5][:4],flush=True)
