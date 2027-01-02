from fd import *
import time
t0=time.time();seed=int(sys.argv[1]);T=float(sys.argv[2]);rng=np.random.default_rng(seed);mu=np.array([.776,.224])
k=2;N1,N2=17*k,24*k;dirs=setup(N1,N2);low=[];n=0
I,J=np.meshgrid(np.arange(N1)/N1,np.arange(N2)/N2,indexing='ij')
def rstart():
    r=rng.random()
    if r<.4: # k dipoles on top of linear
        k1=(0,rng.integers(-1,2)) if rng.random()<.7 else (-1,rng.integers(-2,3))
        p=k1[0]*I+k1[1]*J
        for _ in range(rng.integers(1,4)):
            # finite strip region of other slope
            a,b=rng.random(2);c,d=rng.random(2); q=rng.integers(-2,3,2); sh=rng.uniform(-1,1)
            mask=(((I+sh*J-a)%1)<c)&(((J-b)%1)<d); p=np.where(mask,q[0]*I+q[1]*J+rng.random(),p)
        return p
    if r<.7:
        K=rng.integers(1,4);z=sum((rng.normal()+1j*rng.normal())*np.exp(2j*np.pi*(a*I+b*J)) for a in range(-K,K+1) for b in range(-K,K+1)); return np.angle(z)/2/np.pi
    return start(rng,N1,N2,rng.integers(4))
while time.time()-t0<T*.6:
    p,E=opt(rstart(),dirs,mu,1500);n+=1;low.append((mu@E,tuple(E),p))
low.sort(key=lambda o:o[0]);seen=[]
print(n)
for o in low:
    if any(abs(o[0]-s)<3e-4 for s in seen) or o[0]>6.05: continue
    seen.append(o[0]);p=o[2];line=[round(o[0],4)]
    for u in range(2):
        p=up(p,*p.shape);d=setup(*p.shape);p,E=opt(p,d,mu);line.append((round(mu@E,4),*np.round(E,3)))
    print(*line,flush=True);np.save('s%d_%d.npy'%(seed,len(seen)),p)
    if time.time()-t0>T: break
