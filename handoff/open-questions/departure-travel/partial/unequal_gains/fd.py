# Descent over programs on a grid adapted to the directions w and 24w-17g, with refinement. Its random search missed the brick state. Exploratory, floating point.
import numpy as np,sys
from scipy.optimize import minimize
D=29; cw=13/29;cg=4/29
def setup(N1,N2):
    # step1: (1/N1,0) ; step2: (1/N1,-1/N2) in (w,g) coordinates
    W=np.array([1.,1,2]);G=np.array([0.,0,1]);V=np.array([2.,3,4]);Wp=W-cw*V;Gp=G-cg*V
    return [(1,0,np.linalg.norm(Wp)/N1,cw/N1),(1,-1,np.linalg.norm(Wp/N1-Gp/N2),cw/N1-cg/N2)]
def energy(phi,dirs,mu,nl=None):
    Es=[];G=np.zeros_like(phi);n=phi.size
    for (i,j,l,c0),m in zip(dirs,mu):
        d=np.roll(phi,(-i,-j),(0,1))-phi+c0; d-=np.round(d)
        s=np.sqrt(l*l+D*d*d); Es.append((s/l).mean()); g=m*D*d/s/l/n; G+=np.roll(g,(i,j),(0,1))-g
    return np.array(Es),G
def opt(phi,dirs,mu,it=4000):
    sh=phi.shape
    f=lambda x:(lambda e:(float(mu@e[0]),e[1].ravel()))(energy(x.reshape(sh),dirs,mu))
    r=minimize(f,phi.ravel(),jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxfun=it,maxcor=20))
    p=r.x.reshape(sh); return p,energy(p,dirs,mu)[0]
def start(rng,N1,N2,t):
    I,J=np.meshgrid(np.arange(N1)/N1,np.arange(N2)/N2,indexing='ij')
    k1=[(0,0),(0,1)][rng.integers(2)]; k2=[(-1,0),(-1,-1),(-1,1),(-1,2)][rng.integers(4)]
    a,b,c,d=rng.random(4); c=.1+.8*c; d=.1+.8*d
    if t%4==0: mask=((I-a)%1<c)&((J-b)%1<d)
    elif t%4==1: mask=(I-.5)**2+(J-.5)**2<(c/2)**2
    elif t%4==2: mask=((J-b)%1<d)&(((I+.709*J-a)%1)<c)
    else: mask=(J-b)%1<d
    return np.where(mask,k2[0]*I+k2[1]*J+rng.random(),k1[0]*I+k1[1]*J)
def up(phi,N1,N2):
    # nearest replicate upsample by doubling with circle-midpoints
    def mid(p,ax,c):
        q=np.roll(p,-1,ax); d=q-p+c; d-=np.round(d); m=p+(d-c)/2
        out=np.stack([p,m],ax+1); s=list(p.shape); s[ax]*=2; return out.reshape(s)
    p=mid(phi,0,cw/phi.shape[0]); return mid(p,1,cg/p.shape[1])
if __name__=='__main__':
    k=int(sys.argv[1]);T=int(sys.argv[2]);ups=int(sys.argv[3]);rng=np.random.default_rng(3);mu=np.array([.776,.224])
    N1,N2=17*k,24*k;dirs=setup(N1,N2);out=[]
    for t in range(T):
        p,E=opt(start(rng,N1,N2,t),dirs,mu); out.append((mu@E,tuple(E),t%4,p))
    out.sort(key=lambda o:o[0]); print([(round(o[0],4),o[2]) for o in out[:14]])
    seen=[]
    for o in out:
        if any(abs(o[0]-s)<1e-3 for s in seen) : continue
        seen.append(o[0]); 
        if len(seen)>5: break
        p=o[3]; line=[round(o[0],4)]
        for u in range(ups):
            p=up(p,*p.shape); d=setup(*p.shape); p,E=opt(p,d,mu); line.append((round(mu@E,4),np.round(E,3)))
        print(line); np.save('fd_%d.npy'%len(seen),p)
