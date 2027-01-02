from fractions import Fraction as F
from math import comb
def simplex(A,b,c):
    # max c y, A y <= b, y>=0, b>=0 exact Bland; returns value, dual
    m=len(A);n=len(c)
    T=[[F(x) for x in A[i]]+[F(int(i==j)) for j in range(m)]+[F(b[i])] for i in range(m)]
    z=[F(-x) for x in c]+[F(0)]*m+[F(0)]
    B=[n+i for i in range(m)]
    while 1:
        e=next((j for j in range(n+m) if z[j]<0),None)
        if e is None:break
        l=min((i for i in range(m) if T[i][e]>0),key=lambda i:(T[i][-1]/T[i][e],B[i]))
        p=T[l][e];T[l]=[x/p for x in T[l]]
        for i in range(m):
            if i!=l and T[i][e]: 
                f=T[i][e];T[i]=[x-f*y for x,y in zip(T[i],T[l])]
        f=z[e];z=[x-f*y for x,y in zip(z,T[l])];B[l]=e
    return z[-1],z[n:n+m],{B[i]:T[i][-1] for i in range(m) if B[i]<n}
def go(n,m):
    rows=[];b=[];lab=[]
    for j in range(n+1):
        for r in range(n-j+1):
            rows.append([comb(j,s-r) if r<=s<=r+j else 0 for s in range(n+1)]);b.append(2**(j//2));lab.append((j,r))
    c=[comb(n,s)*m**s*(m+1)**(n-s) for s in range(n+1)]
    v,d,y=simplex(rows,b,c)
    return v,{lab[i]:str(d[i]) for i in range(len(d)) if d[i]},{k:str(x) for k,x in sorted(y.items())}
if __name__=="__main__":
    for m in (1,2,3):
        for n in range(1,9):
            t=(m*m+(m+1)**2)**(n//2)*(m+1)**(n%2)
            v,d,y=go(n,m);print(m,n,v,t,v==t,d,y if n<6 else'')
