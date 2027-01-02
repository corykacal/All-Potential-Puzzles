from lp import simplex
from math import comb,floor
V={}
def low(a,b):
    import functools
    # best product: pairs (3,3)=5,(3,2)=3,(2,2)=2, singles 2,1
    best=0
    for p in range(a//2+1):
        for q in range(min(a-2*p,b)+1):
            ra=a-2*p-q; rb=b-q
            best=max(best,5**p*3**q*2**(rb//2)*2**ra)
    return best
def conv(a,j,r,a1):  # distribution of middles for a full, j pairs, r odd singles
    d=[0]*(a1+1)
    for t in range(a+1):
        for u in range(j+1):
            d[r+t+u]+=comb(a,t)*2**(a-t)*comb(j,u)
    return d
for tot in range(0,7):
    for a in range(0,tot+1):
        b=tot-a
        if a==0: V[a,b]=2**(b//2);continue
        rows=[];rhs=[];lab=[]
        for A in range(a+1):
            for j in range(a-A+1):
                for r in range(a-A-j+1):
                    for i in range(b+1):
                        if A==a and i==b: continue
                        rows.append([2**i*x for x in conv(A,j,r,a)]);rhs.append(V[A,j+i]);lab.append((A,j,r,i))
        c=[2**b*comb(a,s)*2**(a-s) for s in range(a+1)]
        v,d,y=simplex(rows,rhs,c)
        V[a,b]=floor(v)
        print('3^%d 2^%d'%(a,b),'low',low(a,b),'up',V[a,b],str(v),{lab[i]:str(d[i]) for i in range(len(d)) if d[i]} if V[a,b]>low(a,b) or tot<5 else '')
