from geo import *
import sys
def path(N,M,F,g,w,m=0.25):
    # plates 0 (a) and 1 (b); rod 0 and last rod carry the rules, m = share of clearance kept
    X=8*M+2; k=N+M; r1=N+M-1
    b=w.box
    def Q(**kw):
        q=np.zeros((k,6))
        for i in range(N): q[i,1]=kw.get('p%d'%i,0)
        for r in range(M): q[N+r,0]=1 if r in(0,M-1) else .5; q[N+r,2]=0 if r in (0,M-1) else .5
        return q
    return Q
def run(g,verbose=1,frac=.8):
    N=2;M=2;F=[[(0,True),(1,True)],[(1,False),(0,False)]]
    w=World(PR(N,F),g); X=18
    # tilt: (X-g) sin + (1-g) cos <= 2+g - 2m
    m=frac
    th=max(t for t in np.linspace(0,.2,20001) if (X-g)*np.sin(t)+(1-g)*np.cos(t)<=2+g-m*.02)
    q0=np.zeros((4,6)); q0[1,1]=1; q0[2,0]=1; q0[3,0]=1
    q1=q0.copy(); q1[2,1]=-.9*g; q1[3,1]=.9*g
    q2=q1.copy(); q2[0,1]=.5; q2[0,5]=-th
    q3=q2.copy(); q3[2,0]=0
    q4=q3.copy(); q4[1,1]=0
    q5=q4.copy(); q5[3,0]=0
    q6=q5.copy(); q6[0,1]=1; q6[0,5]=0
    q7=q6.copy(); q7[2:,1]=0
    Q=[q0,q1,q2,q3,q4,q5,q6,q7]; ok=True
    print('g',g,'tilt',th,'static',[round(float(w.clear(q)),4) for q in Q])
    for a,b in zip(Q,Q[1:]):
        r=w.certify(a,b); print(r)
        if not r[0]: print(w.clear(a+(b-a)*r[3],detail=True)); ok=False;break
    return ok
for g in map(float,sys.argv[1:]): print(run(g))
