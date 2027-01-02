# Programs on M levels of w-loops, minimum against the linear value for several weights. Exploratory, floating point.
# M levels: states s_j(x), j=0..M-1, u2-step = (a/M? ) chords of displacement (kap/M) w + (1/M) g ; w loops fine
from fd import *
def setupM(N1,M,sh): # integer shift sh of x-grid per level; chord = (sh/N1) w - (1/M) g
    W=np.array([1.,1,2]);G=np.array([0.,0,1]);V=np.array([2.,3,4]);Wp=W-cw*V;Gp=G-cg*V
    return [(1,0,np.linalg.norm(Wp)/N1,cw/N1),(sh,-1,np.linalg.norm(Wp*sh/N1-Gp/M),cw*sh/N1-cg/M)]
def linear(N1,M,sh):
    (i,j,l1,c1),(i2,j2,l2,c2)=setupM(N1,M,sh);R=[]
    for p in range(-3,4):
        for q in range(-5,6):
            d1=p/N1+c1;d2=p*sh/N1-q/M+c2;d2-=round(d2)
            R.append((np.sqrt(1+D*d1*d1/l1**2),np.sqrt(1+D*d2*d2/l2**2)))
    return np.array(R)
def minim(N1,M,sh,mu,T,rng):
    dirs=setupM(N1,M,sh);best=(9e9,)
    I,J=np.meshgrid(np.arange(N1)/N1,np.arange(M)/M,indexing='ij')
    for t in range(T):
        p=rng.integers(-1,2)*I+rng.integers(-2,3)*J
        for _ in range(rng.integers(0,4)):
            a,b,c,d=rng.random(4);s=rng.uniform(-1,1);q=rng.integers(-2,3,2)
            p=np.where((((I+s*J-a)%1)<c)&(((J-b)%1)<d),q[0]*I+q[1]*J+rng.random(),p)
        p,E=opt(p+1e-3*rng.normal(size=p.shape),dirs,mu,1500);
        if mu@E<best[0]: best=(mu@E,E,p)
    return best
if __name__=='__main__':
    rng=np.random.default_rng(0);N1=int(sys.argv[1]);T=int(sys.argv[3])
    for M in eval(sys.argv[2]):
        sh=round(1.4116/M*N1);L=linear(N1,M,sh)
        for m2 in eval(sys.argv[4]):
            mu=np.array([1-m2,m2]);b=minim(N1,M,sh,mu,T,rng);print(M,m2,'lin',round((L@mu).min(),4),'min',round(b[0],4),b[1],flush=True)
