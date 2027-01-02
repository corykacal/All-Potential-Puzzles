# Doubles the number of levels starting from coarse minima. Needs lev2.py. Exploratory, floating point.
from lev2 import *
def dblM(p,sh):
    # p[x,j], chord (x,j)->(x+sh,j-1). insert level between; sh even
    N1,M=p.shape; q=np.roll(p,(-sh,1),(0,1)); c=cw*sh/N1-cg/M
    d=q-p+c; d-=np.round(d); m=p+(d-c)/2          # value at (x+sh/2, j-1/2)
    m=np.roll(m,sh//2,0)
    out=np.zeros((N1,2*M)); out[:,0::2]=p; out[:,1::2]=np.roll(m,-1,1)  # level j-1/2 -> index 2j-1
    return out
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); M=int(sys.argv[2]); m2=float(sys.argv[3]); secs=float(sys.argv[4]);K=int(sys.argv[5]);tgt=int(sys.argv[6])
    N1=12*M;sh=17;mu=np.array([1-m2,m2]);dirs=setupM(N1,M,sh);L=linear(N1,M,sh)@mu
    I,J=np.meshgrid(np.arange(N1)/N1,np.arange(M)/M,indexing='ij');res=[];t0=time.time()
    while time.time()-t0<secs:
        p=rng.integers(-1,2)*I+rng.integers(-2,3)*J
        if rng.random()<.5:
          for _ in range(rng.integers(1,4)):
            a,b,c,d=rng.random(4);s=rng.uniform(-1,1);q=rng.integers(-2,3,2)
            p=np.where((((I+s*J-a)%1)<c)&(((J-b)%1)<d),q[0]*I+q[1]*J+rng.random(),p)
        else: p=np.stack([rng.integers(-1,1)*I[:,0]+rng.random()+ (-(cw)*((I[:,0]-rng.random())%1))*(rng.random()<.6) for _ in range(M)],1)
        p,E=opt(p+1e-3*rng.normal(size=p.shape),dirs,mu,800);res.append((mu@E,p))
    res.sort(key=lambda o:o[0]);seen=[];print(len(res),'lin',L.min())
    fin=[]
    for v,p in res:
        if any(abs(v-a)<2e-4 for a in seen) or min(abs(L-v))<1e-5: continue
        seen.append(v)
        if len(seen)>K: break
        line=[round(v,4)];s=sh;MM=M
        while MM<tgt:
            p=mid(p);p=dblM(p,2*s);MM*=2
            d=setupM(len(p),MM,s);p,E=opt(p,d,mu,1500);line.append(round(mu@E,4))
        print(*line,np.round(E,3),flush=True);fin.append((line[-1],p))
    L2=linear(len(p),MM,s)@mu
    fin=[f for f in fin if min(abs(L2-f[0]))>2e-4]
    if fin: fin.sort(key=lambda o:o[0]);np.save('ref_%s_%s_%s.npy'%tuple(sys.argv[1:4]),fin[0][1])
