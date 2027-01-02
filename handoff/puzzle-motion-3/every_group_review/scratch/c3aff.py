# C3 at 0,4,12 inside affine maps z -> x z + u over a field with 3^k elements
import itertools
def field(k):
    # monic irreducible polynomial of degree k over F3, elements as tuples
    p=3
    def polymul(a,b,mod):
        r=[0]*(2*k-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%p
        for i in range(2*k-2,k-1,-1):
            c=r[i]
            if c:
                for j in range(k): r[i-k+j]=(r[i-k+j]-c*mod[j])%p
                r[i]=0
        return tuple(r[:k])
    els=list(itertools.product(range(p),repeat=k))
    one=tuple([1]+[0]*(k-1))
    for mod in itertools.product(range(p),repeat=k):
        # test that every nonzero element has x^(q-1)=1 and some element has full order
        g=tuple([0,1]+[0]*(k-2)) if k>1 else None
        for g in ([tuple([0,1]+[0]*(k-2))] if k>1 else [(2,)]):
            e=g; n=1
            while e!=one and n<3**k and any(e): e=polymul(e,g,mod); n+=1
            if n==3**k-1 and e==one: return els,(lambda a,b:polymul(a,b,mod)),one
    raise Exception
for k in (1,2,3,4):
    els,mul,one=field(k); zero=tuple([0]*k)
    add=lambda a,b:tuple((i+j)%3 for i,j in zip(a,b))
    neg=lambda a:tuple(-i%3 for i in a)
    nz=[e for e in els if any(e)]
    inv={a:b for a in nz for b in nz if mul(a,b)==one}
    def comp(f,g): return (mul(f[0],g[0]),add(mul(f[0],g[1]),f[1]))  # apply g first
    def finv(f): i=inv[f[0]]; return (i,neg(mul(i,f[1])))
    def pw(f,n):
        r=(one,zero)
        while n:
            if n&1: r=comp(r,f)
            f=comp(f,f); n>>=1
        return r
    found=[]
    for x in nz:
        for y in nz:
            X=(x,zero); Y=(y,one); Z=finv(comp(X,Y))
            D=lambda t: comp(comp(pw(X,t),pw(Y,t)),pw(Z,t))
            a,b=D(4),D(12)
            if a!=(one,zero) and comp(a,a)==b and comp(a,b)==(one,zero): found.append((x,y,a[1],b[1]))
    print(3**k,'slots:',len(found),found[:3],flush=True)
