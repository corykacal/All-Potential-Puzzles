import sys
from math import log2
from itertools import permutations
def legal(s,k):
    # s tuple 0 L,1 C,2 R
    if s.count(1)>k: return False
    for i in range(1,len(s)):
        if s[i]==1 and s[i-1]!=2: return False
    run=0; seen=False
    for i in range(len(s)):
        if s[i]!=2: continue
        m = i+1<len(s) and s[i+1]==1
        if m: run+=1
        else:
            if seen and run%2: return False
            seen=True; run=0
    if seen and run%2: return False
    return True
def nb(s,k):
    for i in range(len(s)):
        for d in(1,-1):
            v=s[i]+d
            if 0<=v<=2:
                t=s[:i]+(v,)+s[i+1:]
                if legal(t,k): yield t,(i+1)*d
def bfs(n,k):
    a=(0,)*n; b=(0,)*(n-1)+(2,)
    D={a:0};C={a:1};F=[a];d=0
    while b not in D:
        d+=1;G=[]
        for s in F:
            for t,_ in nb(s,k):
                if t not in D: D[t]=d;C[t]=0;G.append(t)
                if D[t]==d: C[t]+=C[s]
        F=G
    return D[b],C[b]
def fr(k,R):
    out=[]
    for r in range(R+1):
        F=[1]*(min(r,2*k)+1)
        for l in range(1,k):
            J=min(r,2*(k-l))
            if l%2==0: F=[sum(F[s] for s in range(j,J+1)) for j in range(J+1)]
            else: F=[F[j]+(F[1] if j==0 and r>=1 else 0) for j in range(J+1)]
        out.append(F[0])
    return out
def Zs(N,k):
    h=2*k; f=fr(k,max(1,N-h)) ; Z=[1]*(h+1)
    for n in range(h+1,N+1): Z.append(Z[n-1]*(f[n-h]*f[n-h-1]*Z[n-h])**2)
    return Z[:N+1]
def Ds(N,k):
    # D_m=2(c+D_{m-1}-P_m), a_m=D_m-D_{m-1}-1, P = best k-1 nonadjacent in 1..m-2
    D=[0];a=[0]
    for m in range(1,N+1):
        T=sum(a[j] for j in range(m-2,0,-2)[:k-1]) if m>2 else 0
        D.append(2*(1+D[-1]-T)); a.append(D[m]-D[m-1]-1)
    return D
if __name__=='__main__':
    print(fr(3,10))
    for k in range(1,6):
        for n in range(1,10):
            d,c=bfs(n,k); assert d==Ds(n,k)[n] and c==Zs(n,k)[n],(n,k,d,c,Ds(n,k)[n],Zs(n,k)[n])
        print('k',k,'ok to 9',d,c)
    # best supply table, exact integers Z compare Z_a^(D_b) vs; use high precision log
    from mpmath import mp,mpf,log
    mp.dps=40
    N=400
    import functools
    LZ={};DD={}
    for k in range(1,60):
        h=2*k; f=fr(k,2*k); L=[mpf(0)]*(h+1)
        for n in range(h+1,N+1):
            g=lambda r:f[min(r,2*k)]
            L.append(L[n-1]+2*(log(g(n-h),2)+log(g(n-h-1),2)+L[n-h]))
        LZ[k]=L;DD[k]=Ds(N,k)
    prev=None
    for n in range(1,N+1):
        v=sorted(((LZ[k][n]/DD[k][n],k) for k in range(1,60)),reverse=True)
        b=v[0][1] if v[0][0]>v[1][0]+mpf(10)**-30 else None
        if b!=prev: print('from',n,'best',b, mp.nstr(v[0][0],8),v[1][1],mp.nstr(v[1][0],8)); prev=b
