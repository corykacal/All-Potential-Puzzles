from ub import *
import sys,time
from scipy.optimize import minimize
b=UB(2,[(0,0),(1,1)]); print('V',b.V,'good',b.goodset)
H=b.hollow;P=b.parts()
def fits(C,d): return all(H(x+d[0],y+d[1],z+d[2]) for x,y,z in C)
print('plate places',[[d for d in itertools.product(range(-2,3),range(-2,3),range(-2,3)) if fits(C,d)] for C in P[:2]])
comb=[d for d in itertools.product(range(-2,2*b.V+1),range(-3,4),(-1,0,1)) if fits(P[2],d)]
key=[d for d in itertools.product((-1,0,1),range(-4,3),range(-2,b.V+2)) if fits(P[3],d)]
print(len(comb),len(key),{d[1] for d in comb},{d for d in key if d[1]})
g=float(sys.argv[1]); t=time.time(); w=World(b,g); print('cuboids',[x.n for x in w.b],w.w.n,time.time()-t)
def Q(pl,cx,cy,ky,kz):
    q=np.zeros((4,6)); q[0,0],q[1,0]=pl; q[2,:2]=cx,cy; q[3,1:3]=ky,kz; return q
v=9
qa=Q((0,0),2*v,0,-1,0); qz=Q((1,1),2*v,1,0,0)
print('ends',w.clear(qa,detail=True),w.clear(qz,detail=True))
t=time.time(); w.clear(qa); print('time',time.time()-t)
# key yaw
def tilted(u,pl=(0,0)):
    q=Q(pl,2*v,u[3]*g,0,0); q[3,0]=u[0]*g; q[3,1]=u[1]; q[3,5]=-u[2]; return q
best=None
f=lambda u:-min(w.clear(tilted(u)),w.clear(tilted(u,(1,1))))/g
yc=w.b[3].ref
for z in (1,1.15,1.3,1.5):
    th=(1-4*g)/20*z
    u0=np.array([0,-(.5),th,-.5])
    sim=[u0]+[u0+d for d in np.diag([.5,.15,th*.15,.3])]
    r=minimize(f,u0,method='Nelder-Mead',options=dict(initial_simplex=sim,maxiter=100))
    print(z,r.x,-r.fun*g,flush=True)
    if best is None or r.fun<best.fun: best=r
q=tilted(best.x); print(w.clear(q,detail=True))
if best.fun<0:
    u=best.x; q1=q; q2=tilted(u,(1,1))
    qm=qa.copy(); qm[2,1]=u[3]*g
    Qs=[qa,qm,q1,q2]
    for a,c in zip(Qs,Qs[1:]):
        r=w.certify(a,c); print(r,flush=True)
        if not r[0]: print(w.clear(a+(c-a)*r[3],detail=True))
    np.save('q2.npy',q2)
