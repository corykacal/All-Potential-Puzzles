"""Exploratory. One hand-made one-slider device Q against the five-opening device P. It fails on CE (1.618) and BD (1.307), D = 0.4."""
from carrier import *
import time
def evalD(P,Q,D,eps,N=20,T=80):
    F=Fam(P,Q,N,GOOD); return F.top(D,eps,T)
def QPmax(P,Q,k=5):
    # sup Q-P: monotone folded laps
    c=Q.mean(1); o=sorted(range(k),key=lambda i:c[i]); best=(-9,)
    for r in range(2,k+1):
        for s in itertools.combinations(o,r):
            w=tuple(s)+tuple(s[-2:0:-1]); best=max(best,((lapQ1(Q,w)-lapP(P,w))/len(w),"".join(names[i] for i in w)))
    return best
def worst(P,Q,nmax=6,top=8):
    L=[]
    for n in range(2,nmax+1):
        for w in laps(len(P),n): L.append(((lapP(P,w)-lapQ1(Q,w))/n,"".join(names[i] for i in w)))
    L.sort(reverse=True); return L[:top]
if __name__=="__main__":
    Q=np.array([[0,0],[.05,.05],[1.15,1.15],[-.05,-.05],[-1.15,-1.15]])
    P,info=design(.3,.5,2.,1,1,1,1,[.1,.1]+[.1]*8,Q)
    t=time.time(); r=evalD(P,Q,.4,0.); print(r[0],r[1],time.time()-t)
    print(worst(P,Q)); print(QPmax(P,Q)); print(time.time()-t)
