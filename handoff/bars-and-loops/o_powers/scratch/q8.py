import sys
from math import gcd
def inv(a,p): return pow(a,-1,p)
def mulm(A,B,p): a,b,c,d=A; e,f,g,h=B; return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
def powm(A,n,p):
    R=(1,0,0,1)
    while n:
        if n&1: R=mulm(R,A,p)
        A=mulm(A,A,p); n>>=1
    return R
def invm(A,p): a,b,c,d=A; return (d%p,-b%p,-c%p,a%p)
def primroot(p):
    fs=[q for q in range(2,p) if (p-1)%q==0 and all(q%r for r in range(2,int(q**.5)+1))]
    for g in range(2,p):
        if all(pow(g,(p-1)//q,p)!=1 for q in fs): return g
def order_traces(p):
    # map trace -> order in SL2(p) for semisimple elements
    out={}
    for x in range(p):
        if (x*x-4)%p==0: continue
        A=(0,p-1,1,x); R=A; n=1
        while R!=(1,0,0,1): R=mulm(R,A,p); n+=1
        out[x]=n
    return out
def oddpart(n,bad):
    for q in bad:
        while n%q==0: n//=q
    return n
def search(p,bad=(2,),limit=10**9,first=True):
    """X split, Z nonsplit, projective orders prime to bad, product of the two signs = -1"""
    ot=order_traces(p); res=[]
    split={}; non={}
    for x,n in ot.items():
        sp=pow(x*x-4,(p-1)//2,p)==1
        (split if sp else non)[x]=n
    N=oddpart(p-1,bad); M=oddpart(p+1,bad)
    for x,n in split.items():
        pn=n//2 if n%2==0 else n
        if pn!=N: continue
        for z,m in non.items():
            pm=m//2 if m%2==0 else m
            if pm!=M: continue
            if (n%2==0)==(m%2==0): continue  # need sign product -1
            Z=(0,p-1,1,z); Y=(1,(x-z)%p,0,1); X=invm(mulm(Y,Z,p),p)
            assert (X[0]+X[3]-x)%p==0
            A=mulm(X,X,p); C=mulm(Z,Z,p)
            OA=[(1,0)]; 
            for i in range(pn-1): u=OA[-1]; OA.append(((A[0]*u[0]+A[1]*u[1])%p,(A[2]*u[0]+A[3]*u[1])%p))
            OC=[(1,0)]
            for i in range(pm-1): u=OC[-1]; OC.append(((C[0]*u[0]+C[1]*u[1])%p,(C[2]*u[0]+C[3]*u[1])%p))
            # g with g w = u, g u = -w
            cov={}
            for c,w in enumerate(OC):
                for a,u in enumerate(OA):
                    d=(w[0]*u[1]-w[1]*u[0])%p
                    if d==0: continue
                    di=inv(d,p)
                    # g = [u,-w] [w,u]^{-1}; [w,u]^{-1} = 1/d [[u1,-u0],[-w1,w0]]
                    g00=(u[0]*u[1]+w[0]*w[1])*di%p; g01=(-u[0]*u[0]-w[0]*w[0])*di%p
                    g10=(u[1]*u[1]+w[1]*w[1])*di%p
                    cov.setdefault((g00,g01,g10),[]).append((a,c))
            dbl=[g for g in cov if (-g[0]%p,-g[1]%p,-g[2]%p) in cov]
            ds=set(dbl)
            for i in range(len(dbl)):
                g=dbl[i]
                for j in range(i+1,len(dbl)):
                    h=dbl[j]
                    # trace of gh = 2 g00 h00 + g01 h10 + g10 h01
                    if (2*g[0]*h[0]+g[1]*h[2]+g[2]*h[1])%p: continue
                    k=((g[0]*h[0]+g[1]*h[2])%p,(g[0]*h[1]-g[1]*h[0])%p,(g[2]*h[0]-g[0]*h[2])%p)
                    if k in ds:
                        res.append((p,x,z,pn,pm,g,h,k))
                        if first: return res
    return res
if __name__=="__main__":
    bad=tuple(int(c) for c in sys.argv[1].split(','))
    lo,hi=int(sys.argv[2]),int(sys.argv[3])
    for p in range(lo,hi):
        if p<5 or any(p%q==0 for q in range(2,int(p**.5)+1)): continue
        r=search(p,bad)
        if r: print(p,p%8,r[0],flush=True)
