"""Exploratory and unfinished. Random local search for a one-slider Q that makes every route outside the two loops worse.
Usage: fence_search.py SEED SECONDS. The penalty for leaving the order E D A B C was wrong in the two runs made so far
(seeds 1 and 2, 100 seconds each, final excess 0.45 D and 0.29 D). Both left that order, so they are no evidence.
The penalty is corrected below. The corrected program has not been run."""
from fence_check import *
import sys
def sep(P1,P2):
    """max over candidate axes of the gap (positive if disjoint)"""
    best=-9
    for V in (P1,P2):
        for i in range(len(V)):
            for j in range(i):
                e=V[i]-V[j]; n=np.array([-e[1],e[0]]); L=np.hypot(*n)
                if L<1e-9: continue
                n/=L
                for s in (1,-1):
                    best=max(best,(P2@(s*n)).min()-(P1@(s*n)).max())
    # also segment directions/perp
    for V in (P1,P2):
        if len(V)==2:
            e=V[1]-V[0]; n=e/np.hypot(*e)
            for s in (1,-1): best=max(best,(P2@(s*n)).min()-(P1@(s*n)).max())
    return best
def build(x):
    eta=.02+.38*abs(x[0])%0.4; eta=min(max(eta,.02),.4)
    b=min(max(x[1],.05),1.); bp=max(x[2],1.)
    W,H,W2,H2=np.abs(x[3:7])+.2
    ext=np.abs(x[7:17])+.01
    dl,bl,g1,g2=np.abs(x[17:21]); lens=np.abs(x[21:26])
    # Q order E D A B C ; A=[0,la], B=[la+bl, +lb], D=[-dl-ld,-dl], C=[hiB+g1,..]
    la,lb,lc,ld,le=lens*np.array([1,1,0,1,0])+1e-6
    loB=la+bl+1e-6; hiB=loB+lb; loC=hiB+g1+1e-6; hiD=-dl-1e-6; loD=hiD-ld
    Q1=2*(loC-hiD); Q2=Q1+2*(W2+H2-W-H); hiE=loB-Q2/2
    Q=np.array([[0,la],[loB,hiB],[loC,loC+lc],[loD,hiD],[hiE-le,hiE]])
    D=(2*W+2*H-Q1)/4
    P,info=design(eta,b,bp,W,H,W2,H2,ext,Q)
    bad=max(0,hiE-loD+.001)
    return P,Q,D,bad,info,eta
def cost(x,eps=.02,N=10,T=40,full=False):
    P,Q,D,bad,info,eta=build(x)
    pen=10*bad+10*max(0,.05-D)+10*max(0,info['b']*1.0-info['bp']*.95)+10*max(0,info['dp']-info['d']*.95)
    for i in range(5):
        for j in range(i):
            s=sep(P[i],P[j]); pen+=5*max(0,.03-s)
    if info['xB']<0 or info['xD']>0: pen+=5
    if pen>3: return 10+pen
    lo,hi,h=Fam(P,Q,N,GOOD).top(D,eps,T)
    v=(h[-1]-h[T//2-1])/(T-T//2)
    qp=QPmax(P,Q)[0]
    c=max(v,0)/max(D,.05)+ 3*max(0,qp-D+.02)/max(D,.05)+pen
    if full: return c,v,D,qp,pen
    return c
if __name__=="__main__":
    seed=int(sys.argv[1]); rng=np.random.default_rng(seed)
    t=time.time(); best=None
    for start in range(40):
        x=np.concatenate([[rng.random()],[rng.uniform(.1,1)],[rng.uniform(1,4)],rng.uniform(.5,1.2,4)*[1,1,1,1],rng.uniform(.0,.3,10),rng.uniform(0,.2,2),rng.uniform(.3,1.5,2),rng.uniform(0,.1,5)])
        c=cost(x)
        if best is None or c<best[0]: best=(c,x)
    c,x=best; sg=.3; 
    while time.time()-t<float(sys.argv[2]) and c>1e-7:
        m=rng.random(len(x))<rng.choice([.1,.3,1.]); 
        y=x+m*rng.normal(size=len(x))*sg*rng.choice([.1,.3,1])*np.maximum(np.abs(x),.1)
        cy=cost(y)
        if cy<=c: c,x=cy,y; sg=min(sg*1.3,1.)
        else: sg=max(sg*.99,.02)
    print(seed,c,cost(x,full=True)); np.save(f"b{seed}.npy",x)
    P,Q,D,bad,info,eta=build(x); print("D",D,"eta",eta,info); print(Q)
    for a,p in zip(names,P): print(a,p.round(3).tolist())
    print(worst(P,Q,5)[:6],QPmax(P,Q))
