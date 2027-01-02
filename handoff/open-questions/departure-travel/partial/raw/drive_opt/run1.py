from fem import *
import sys
th=[(1.,0.)]
d1=unit((1,0)); d2=unit((1,-.709))
mu=np.array([.777,.223]); dirs=[d1,d2]
rng=np.random.default_rng(int(sys.argv[2])); N=int(sys.argv[1]);m=Mesh(N,N)
I,J=np.meshgrid(np.arange(N)/N,np.arange(N)/N,indexing='ij')
# sanity
p0=np.zeros((N,N)); print('a0',m.energy(p0,m.lifts(p0),dirs,mu)[0], 'c',cw,cg)
out=[]
for t in range(int(sys.argv[3])):
    k1=[(0,0),(0,1)][rng.integers(2)]; k2=[(-1,0),(-1,-1),(-1,1),(-1,2)][rng.integers(4)]
    a,b,c,d=rng.random(4); c=.2+.6*c; d=.2+.8*d
    if t%3==0: mask=((I-a)%1<c)&((J-b)%1<d)
    elif t%3==1: mask=(I-.5)**2+(J-.5)**2<(c/2)**2
    else: mask=((J-b)%1<d)&(((I+.7*J-a)%1)<c)
    q=np.where(mask,k2[0]*I+k2[1]*J+rng.random(),k1[0]*I+k1[1]*J)
    phi,E,nv=m.opt(q,dirs,mu); out.append((mu@E,E,nv,t%3,k1,k2)); 
    if mu@E<=min(o[0] for o in out): np.save('best%d.npy'%N,phi)
out.sort(key=lambda o:o[0])
for o in out[:12]: print(o)
