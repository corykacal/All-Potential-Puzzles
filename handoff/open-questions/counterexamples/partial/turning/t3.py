from geo import *
import sys,time
from scipy.optimize import minimize
def world(M,g,N=2):
    F=[[(0,True),(1,True)]]+[[(0,True),(0,False)]]*(M-2)+[[(1,False),(0,False)]]
    return World(PR(N,F),g)
def run(M,g,w=None):
    w=world(M,g); N=2; X=8*M+2; k=N+M; r0=N; r1=N+M-1
    def poses(v):
        th,sc,e,dx=v
        q0=np.zeros((k,6)); q0[1,1]=1; q0[2:,0]=.5; q0[2:,2]=.5
        for r in (r0,r1): q0[r,0]=1;q0[r,2]=0
        q1=q0.copy(); q1[r0,1]=-g+e*g; q1[r1,1]=g-e*g
        q2=q1.copy(); q2[0,1]=sc; q2[0,5]=-th; q2[0,0]=dx
        q3=q2.copy(); q3[r0,0]=0
        return q0,q1,q2,q3
    c=lambda v: -w.clear(poses(v)[3])/g
    th0=(1-4*g)/(8*M-4)*1.01
    r=min((minimize(c,[th0*z,.5+th0,.05,0],method='Nelder-Mead',options=dict(initial_simplex=[[th0*z+i*th0*.05*(j==0 or 0) if 0 else th0*z*(1+.03*(j==1)),.5+th0+.03*(j==2),.05+.05*(j==3),.2*g*(j==4)] for j in range(5) for i in (0,)],maxiter=150)) for z in (1,1.05)),key=lambda r:r.fun)
    th,sc,e,dx=r.x; c=-r.fun*g; q0,q1,q2,q3=poses(r.x)
    print('M',M,'g',g,'g*8M',g*8*M,'tilt*X',th*X,'centre',sc,'static',c,flush=True)
    if c<=0: return False
    q4=q3.copy(); q4[1,1]=0
    q5=q4.copy(); q5[r1,0]=0
    q6=q5.copy(); q6[0,1]=1; q6[0,5]=0
    q7=q6.copy(); q7[2:,1]=0
    Q=[q0,q1,q2,q3,q4,q5,q6,q7]; low=9;n=0
    for j,(a,b) in enumerate(zip(Q,Q[1:])):
        r=w.certify(a,b); low=min(low,r[1]); n+=r[2]
        if not r[0]: print('  fail at stage',j,r,w.clear(a+(b-a)*r[3],detail=True)); return False
    print('  certified, least clearance',low,'samples',n); return True
if __name__=='__main__':
    for M,f in ((2,1.35),(2,1.6),(3,1.6),(4,1.6),(6,1.6),(8,1.6)):
        t=time.time(); print(run(M,f/(8*M)),round(time.time()-t,1),'sliding width',1/(M+3))
