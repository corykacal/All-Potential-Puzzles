from fractions import Fraction as F
from itertools import product, combinations
import random
random.seed(2)
# ---- Offset closed form
def offset(word,rho,d,fine):
    # positions multiples of 1/fine ; if d: only multiples of 1/d
    S=[F(i,fine) for i in range(fine+1)]
    if d: S=[F(i,d) for i in range(d+1)]
    pose=lambda c,s:(s,1-s,s) if c=='A' else (s,s,1+s)
    dist=lambda p,q:rho*(abs(p[0]-q[0])+abs(p[1]-q[1]))+abs(p[2]-q[2])
    z=(F(0),)*3
    V={s:dist(z,pose(word[0],s)) for s in S}
    for a,b in zip(word,word[1:]): V={t:min(V[s]+dist(pose(a,s),pose(b,t)) for s in S) for t in S}
    return len(word)+2+min(V[s]+dist(pose(word[-1],s),z) for s in S)
n=0
for k in range(1,7):
    for st in 'AB':
        w=''.join('AB'[(i+(st=='B'))%2] for i in range(2*k+1))
        for rho in(F(1,4),F(1,2),F(7,8),F(1),F(9,8),F(3,2),F(2)):
            lam=1+2*k*(rho-1) if st=='A' else -1+2*(k-1)*(rho-1)
            T0=4*k+4+2*rho; free=T0+min(0,lam)
            assert offset(w,rho,None,8)==free,(w,rho)
            for d in(1,2,3,4,5):
                assert offset(w,rho,d,1)==free+(lam/d if lam>0 and d%2 else 0),(w,rho,d)
                n+=1
print('offset cases',n)
# ---- three openings: number of reachable differences, rational case
def diffs(u,v,H):
    S={H};Q=[H]
    while Q:
        x=Q.pop()
        for y in(min(H,x+u),max(-H,x-v)):
            if y not in S: S.add(y);Q.append(y)
    return len(S)
from math import gcd,floor
n=0
for p in range(1,8):
    for q in range(1,8):
        if gcd(p,q)>1: continue
        for g in(F(1),F(1,2),F(2,3),F(5,7)):
            for H in(F(1),F(3,2),F(5,3),F(7,2),F(4),F(9,2),F(11,3)):
                u,v=p*g,q*g
                if u+v>2*H: continue
                N=floor(2*H/g); want=N+1 if (2*H/g).denominator==1 else 2*(N+1)
                assert diffs(u,v,H)==want,(u,v,H,diffs(u,v,H),want); n+=1
for b in range(2,14):
    for a in range(1,b):
        if gcd(a,b)>1: continue
        t=F(a,b); assert diffs(1+t,2-t,F(3,2))==3*b//gcd(3,a+b)+1; n+=1
print('state counts',n)
# ---- residual module
n=0
for h in range(1,5):
    for j in range(1,5):
        for r in range(0,7):
            # DP over integer grid, pair (x,y), expensive letter E alternating with O
            def cost(word):
                pts={'E':[(x,y) for y in range(h+1) for x in range(2+h-y,3+h)],'O':[(x,y) for y in range(h+1) for x in(0,1)]}
                V={(0,0):0}
                for c in word: V={q:min(V[p]+abs(p[0]-q[0])+j*abs(p[1]-q[1]) for p in V) for q in pts[c]}
                return min(V[p]+p[0]+j*p[1] for p in V)
            for w in (['E']+['O','E']*(r-1),['O']+['E','O']*r) if r else (['O'],):
                assert cost(w)==(0 if r==0 else 2+2*r+2*h*min(r,j)),(h,j,r,w); n+=1
print('triangle modules',n)
# ---- unequal teeth: longest strict chain in one lane by linear programming
from scipy.optimize import linprog
n=0
for _ in range(400):
    p,q,e=[F(random.randint(0,9),random.choice([10,20,40])) for _ in range(3)]
    T,V=1-e,1+e; al=(1-p)/(1+p); be=(1-q)/(1+q)
    f=lambda x:(V-be*T+be*x)/al
    x=F(0);R=0
    while x<T and R<9: x=f(x);R+=1
    R=R if x>=T else 99
    def feas(r):
        # a_i,b_j >0 nominal; ladder: pair (i,j) fits iff i<=j reversed
        A=[];B=[]
        for i in range(r):
            for j in range(r):
                row=[0.]*(2*r+1)
                if i<=j: row[i]=float(1+p);row[r+j]=float(1+q);row[-1]=1;A.append(row);B.append(float(T))
                else: row[i]=-float(1-p);row[r+j]=-float(1-q);row[-1]=1;A.append(row);B.append(-float(V))
        for i in range(2*r): row=[0.]*(2*r+1);row[i]=-1;row[-1]=1;A.append(row);B.append(0)
        s=linprog([0]*(2*r)+[-1],A,B,bounds=[(None,None)]*(2*r)+[(None,1)],method='highs'); return -s.fun
    for r in range(1,7):
        m=feas(r)
        if r<=min(R,6) : assert m>1e-9 or R==99 and m>-1e-9,(p,q,e,r,R,m)
        else: assert m<1e-9,(p,q,e,r,R,m)
        n+=1
print('ladder programs',n)
