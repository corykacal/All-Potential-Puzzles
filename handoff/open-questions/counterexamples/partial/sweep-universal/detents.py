"""Infinite detents: compare the closed price formula to a linear program over the parallelograms, exact-ish"""
import numpy as np, itertools, random
from scipy.optimize import linprog
from fractions import Fraction as F
def walls(rho):
    al=(1-rho)/3
    f={'A':(1,lambda u,b:1/3+rho*(2/3-u)+al*b),'B':(-1,lambda u,b:1/3+rho*(u-1/3)+al*b),'C':(-1,lambda u,b:2/3-rho*(u-1/3)-al*b),'D':(1,lambda u,b:2/3+rho*(u-2/3)-al*b)}
    w={'A':lambda u,v:(3+u,3+v),'B':lambda u,v:(1+v,3+u),'C':lambda u,v:(1+u,1+v),'D':lambda u,v:(3+v,1+u)}
    return al,f,w
def lp(word,rho):
    al,f,w=walls(rho); n=len(word)
    # vertices of each parallelogram, convex weights
    P=[]
    for ch,b in word:
        a,g=f[ch]; vs=[]
        for u in(0,1):
            for s in(0,al/2): vs.append(w[ch](u,g(u,b)+a*s))
        P.append(vs)
    nv=4*n; nt=2*(n+1); c=np.r_[np.zeros(nv),np.ones(nt)]
    Ae=np.zeros((n,nv+nt)); 
    for i in range(n):Ae[i,4*i:4*i+4]=1
    A=[];b=[]
    for i in range(n+1):
        for k in(0,1):
            row=np.zeros(nv+nt)
            if i<n:
                for j in range(4):row[4*i+j]+=P[i][j][k]
            if i>0:
                for j in range(4):row[4*(i-1)+j]-=P[i-1][j][k]
            for s in(1,-1):
                r=s*row; r[nv+2*i+k]=-1; A.append(r); b.append(0)
    res=linprog(c,A_ub=np.array(A),b_ub=b,A_eq=Ae,b_eq=np.ones(n),method='highs'); return res.fun+n+2
def formula(bits,rho):
    n=len(bits); al=(1-rho)/3; Q=sum((-1)**i*b for i,b in enumerate(bits)); tn=1/3+2/3*rho**n+al*sum(b*rho**(n-1-i) for i,b in enumerate(bits))
    return 3*n+12+2/(1+rho)*((1+2*rho)/3+al*Q+rho*tn)
mx=0;k=0;random.seed(0)
for rho in(.05,.25,.5,.618,.9,.99):
    for n in(1,5,9):
        for bits in (itertools.product((0,1),repeat=n) if n<9 else [tuple(random.randint(0,1) for _ in range(9)) for _ in range(20)]):
            wd=[('ABCD'[i%4],b) for i,b in enumerate(bits)]; d=abs(lp(wd,rho)-formula(bits,rho)); mx=max(mx,d);k+=1
print('detents',k,'max gap',mx)
print(lp(list(zip('ABCDA',(1,0,0,0,0))),.25),14507/512, lp(list(zip('ABCDA',(0,0,0,0,1))),.25),7279/256,142/5)
# exact distinctness
def ex(bits,p,q):
    rho=F(p,q);al=(1-rho)/3;n=len(bits);z=F(2,3);Q=0
    for i,b in enumerate(bits): z=rho*z+al*b;Q+=(-1)**i*b
    return 3*n+12+2/(1+rho)*((1+2*rho)/3+al*Q+rho*(F(1,3)+z))
for p,q in((1,4),(1,2),(2,3),(3,4),(9,10),(1,7)):
    for n in(1,5,9,13):
        v=sorted(ex(b,p,q) for b in itertools.product((0,1),repeat=n)); g=min(b-a for a,b in zip(v,v[1:])); step=2*(1-F(p,q))/3/q**(n-1)
        assert len(set(v))==2**n and g>=step and (p>1 or g==step) and all(((x-v[0])/step).denominator==1 for x in v),(p,q,n,g,step)
print('distinct ok')
