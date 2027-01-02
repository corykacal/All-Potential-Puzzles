"""Exploratory. The slope family of the five-opening device and its bill on words of up to four loops."""
from core import *
names="ABCDE"
LOOPS=["ABCD","ABED"]
GOOD=goodset(LOOPS,names)
def design(eta,b,bp,W,H,W2,H2,ext,Q,M1=2.,M2=1/3.,sA=1.):
    T=2+sA*eta
    l1=M1*sA; l2=M2/sA
    d=(T+2*l1/b-l1*(2+eta))/2; c=b*d/l1
    dp=2/(2+eta+2*bp*l2-l2*T); e=l2*bp*dp
    a0,a1,b0,b1,c0,c1,d0,d1,e0,e1=ext
    # A slope -sA segment: (t,-sA t)
    A=[(-a0,sA*a0),(a1,-sA*a1)]
    xB=(H2-b*W)/(bp-b); xD=(dp*W2-H)/(d-dp)
    B=[(-b0,-H2-bp*b0),(xB,b*(xB-W)),(W+b1,b*b1)]
    D=[(-W2-d0,-dp*d0),(xD,H+d*xD),(d1,H+d*d1)]
    C=[(W-c0,H+c*c0),(W+c1,H-c*c1)]
    E=[(-W2-e0,-H2+e*e0),(-W2+e1,-H2-e*e1)]
    P=[np.array(v,float) for v in (A,B,C,D,E)]
    return P,dict(b=b,c=c,d=d,bp=bp,dp=dp,e=e,xB=xB,xD=xD)
if __name__=="__main__":
    Q=np.array([[0,0],[.05,.05],[1.15,1.15],[-.05,-.05],[-1.15,-1.15]])
    P,info=design(.3,.5,2.,1,1,1,1,[.1]*10,Q)
    print(info); print(P)
    for L in LOOPS: 
        w=tuple(names.index(x) for x in L); print(L,lapP(P,w),lapQ1(Q,w))
    for n in range(1,5):
        for ws in itertools.product(LOOPS,repeat=n):
            L="".join(ws); w=tuple(names.index(x) for x in L); print(L,round(lapP(P,w)/len(w),6),lapQ1(Q,w)/len(w))
