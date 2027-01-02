from geo import *
import sys,time
from scipy.optimize import minimize
def run(N,g):
    F=[[(0,True),(N-1,True)],[(N-1,False),(0,False)]]; w=World(PR(N,F),g); k=N+2
    L=3*N+4
    def st(u,a,b):
        q=np.zeros((k,6)); q[1:N-1,1]=.5; q[0,1]=a; q[N-1,1]=b; q[N]=[u[0],0,0,0,0,u[1]]; q[N+1,0]=b; return q
    f=lambda u:-min(w.clear(st(u,0,1)),w.clear(st(u,0,0)),w.clear(st(u,1,0)))/g
    th=(1-2*g)/(3*(N-1)); th2=1/L; best=None
    for t in (th,th*1.03,(th+th2)/2):
      for s in (.4,.5,.6):
        r=minimize(f,[s,t],method='Nelder-Mead',options=dict(initial_simplex=[[s,t],[s+.05,t],[s,t*1.03]],maxiter=80))
        if best is None or r.fun<best.fun: best=r
    u=best.x; print('N',N,'g',g,'g*N',g*N,'sliding',1/(N+3),'tilt*L',u[1]*L,'x',u[0],'static',-best.fun*g,flush=True)
    if best.fun>=0: return False
    qs=[]
    def add(q,**kw):
        q=q.copy(); qs.append(q); return q
    q=st([1,0],0,1); q[N+1,0]=1; q[N+1,2]=0; add(q)          # a=0,b=1, rods at the place of the met choice
    def rod(q,x,t): q=q.copy(); q[N,0]=x;q[N,5]=t; return q
    q=rod(q,*u); add(q)
    q=q.copy(); q[N-1,1]=0; add(q)
    q=q.copy(); q[N+1,0]=0; add(q)
    q=q.copy(); q[0,1]=1; add(q)
    q=rod(q,0,0); add(q)
    low=9;n=0
    for a,b in zip(qs,qs[1:]):
        r=w.certify(a,b); low=min(low,r[1]);n+=r[2]
        if not r[0]: print(' fail',r,w.clear(a+(b-a)*r[3],detail=True)); return False
    print(' certified',low,n); np.save('rod_N%d.npy'%N,np.array(qs)); return True
for N,g in ((10,.075),(14,.055)): print(run(N,g),flush=True)
