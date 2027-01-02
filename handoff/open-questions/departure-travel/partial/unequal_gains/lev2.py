# As mlev.py with more starting states and refinement along w. Needs mlev.py and fd.py. Exploratory, floating point.
from mlev import *
import time
def mid(p): # double N1
    q=np.roll(p,-1,0);c=cw/len(p);d=q-p+c;d-=np.round(d);m=p+(d-c)/2;return np.stack([p,m],1).reshape(2*len(p),-1)
def run(M,N0,m2,secs,ups,rng):
    N1=N0;sh=17*N1//(12*M);assert 12*M*sh==17*N1,(N1,M)
    dirs=setupM(N1,M,sh);mu=np.array([1-m2,m2]);L=linear(N1,M,sh)@mu;t0=time.time();res=[]
    I,J=np.meshgrid(np.arange(N1)/N1,np.arange(M)/M,indexing='ij')
    while time.time()-t0<secs:
        p=rng.integers(-1,2)*I+rng.integers(-2,3)*J
        if rng.random()<.5:
          for _ in range(rng.integers(1,4)):
            a,b,c,d=rng.random(4);s=rng.uniform(-1,1);q=rng.integers(-2,3,2)
            p=np.where((((I+s*J-a)%1)<c)&(((J-b)%1)<d),q[0]*I+q[1]*J+rng.random(),p)
        else:
          p=p+rng.random(M)[None,:]*(rng.random()<.5)
          # each level a step-like or linear profile
          p=np.stack([rng.integers(-1,1)*I[:,0]+rng.random()+ (-(cw)*((I[:,0]-rng.random())%1))*(rng.random()<.6) for _ in range(M)],1)
        p,E=opt(p+1e-3*rng.normal(size=p.shape),dirs,mu,800);res.append((mu@E,E,p))
    res.sort(key=lambda o:o[0]);out=[];seen=[]
    lins=np.unique(np.round(L,4))
    for v,E,p in res:
        if any(abs(v-a)<2e-4 for a in seen) or v>6.3 or min(abs(L-v))<1e-5: continue
        seen.append(v);line=[round(v,4)]
        for u in range(ups):
            p=mid(p);p,E=opt(p,setupM(len(p),M,sh*2**(u+1)),mu,1500);line.append(round(mu@E,4))
        out.append((line,np.round(E,3),p))
        if len(out)>=4:break
    print(M,m2,'n',len(res),'lin',round(L.min(),5),[(o[0],o[1]) for o in out],flush=True)
    return out
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[2]))
    for a in eval(sys.argv[1]): run(*a,rng)
