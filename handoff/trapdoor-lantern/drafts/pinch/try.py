import sys,math,numpy as np; sys.path.insert(0,'/home/user/work/lantern/theory/pinch'); import gate as G
r,c=8,5.6
F=np.array([[[-40,0],[0,0]],[[0,0],[0,-40]]],float)
K=np.array([[[0,c],[0,40]],[[0,c],[40,c]]],float)
p=np.array([-.5,8.])
for g in [7.6,8.5,10,12,13.5,14.2,14.3,14.6,14.9,14.98,14.995]:
    Kg=K+[g,0]; p0=np.array([min(-.0,g-8-1e-9),8.0]) if p is None or p[0]<=0.001 else p
    P=np.concatenate([F,Kg]); q=G.rest(p0+[1e-3 if g>8.1 else 0,1e-3],P,r)
    if q is None: print(g,'fell');continue
    Nf,Nc=G.contacts(q,F,r),G.contacts(q,Kg,r); D=math.hypot(g,c)
    print(g,q,len(Nf),len(Nc),G.least_friction(Nf,Nc,np.array([-1.,0])), math.tan(math.acos(min(1,D/16))) ); p=q
