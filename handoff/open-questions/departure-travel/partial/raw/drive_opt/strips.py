from relax import *
import sys
N=int(sys.argv[1]); dd=eval(sys.argv[2]); T=int(sys.argv[3]); rng=np.random.default_rng(1)
dirs=setup(N,dd);mu,val,act=game(N,dirs)
if len(sys.argv)>4: mu=np.array(eval(sys.argv[4])); 
print(mu,val,act)
f=lambda x:(lambda e:(e[0],e[1].ravel()))(energy(x.reshape(N,N),N,dirs,mu))
I,J=np.meshgrid(np.arange(N),np.arange(N),indexing='ij')
y=((I-2*J)%N)/N
L=lambda k:(k[0]*I+k[1]*J)/N
ks=[(0,0),(1,-2),(-1,1),(0,-1),(-2,3)]
out=[]
for t in range(T):
    k1=ks[rng.integers(2)];k2=ks[2+rng.integers(3)]
    d=rng.random()
    if t%3==0: mask=y<d
    elif t%3==1:
        r=rng.uniform(.05,.45); mask=(I/N-.5)**2+(J/N-.5)**2<r*r
    else:
        mask=(y<d)&(((J/N))<rng.random())
    q=np.where(mask,L(k2)+rng.random(),L(k1))
    r=minimize(f,q.ravel(),jac=True,method='L-BFGS-B',options=dict(maxiter=5000,maxfun=6000))
    out.append((round(r.fun,5),t%3,k1,k2,round(d,2)))
out.sort(key=lambda a:a[0])
for o in out[:25]: print(o)
