import itertools, sys
from functools import lru_cache
n=2
full=(1<<n)-1
faces=sorted(range(1,1<<n),key=lambda f:(bin(f).count('1'),f))
idx={f:i for i,f in enumerate(faces)}
down=[sum(1<<idx[g] for g in range(1,f+1) if g&f==g) for f in faces]
# complexes as bitmasks over faces index
cs=[]
def gen(i,cur):
    if i==len(faces): cs.append(cur); return
    gen(i+1,cur)
    if (down[i]&~(1<<i))&~cur==0: gen(i+1,cur|1<<i)
gen(0,0)
cs=sorted(set(cs),key=lambda c:(bin(c).count('1'),c))
print(len(cs))
dim=[bin(f).count('1')-1 for f in faces]
bd=[0]*len(faces)
for i,f in enumerate(faces):
    for b in range(n):
        if f>>b&1 and f!=1<<b: bd[i]|=1<<idx[f^(1<<b)]
# chains as bitmasks over faces. cycles reduced in degree d
def span_basis(vs):
    B={} 
    for v in vs:
        while v:
            h=v.bit_length()-1
            if h in B: v^=B[h]
            else: B[h]=v;break
    return B
def red(B,v):
    h=v.bit_length()-1
    for b in sorted(B,reverse=True):
        if v>>b&1: v^=B[b]
    return v
@lru_cache(None)
def hom(c):
    """list of (deg,cycle) basis, with boundary space; returns cycles basis for H and B"""
    out=[]
    bds={}
    for d in range(0,n):
        fs=[i for i in range(len(faces)) if c>>i&1 and dim[i]==d]
        up=[bd[i] for i in range(len(faces)) if c>>i&1 and dim[i]==d+1]
        # kernel of bd (augmented at d=0)
        piv={};ker=[]
        for i in fs:
            v=bd[i] if d>0 else 1
            t=1<<i
            while v:
                h=v.bit_length()-1
                if h in piv: v^=piv[h][0]; t^=piv[h][1]
                else: piv[h]=(v,t);break
            if v==0: ker.append(t)
        B=span_basis(up)
        bds[d]=dict(B)
        # complement basis
        BB=dict(B)
        for z in ker:
            v=z
            while v:
                h=v.bit_length()-1
                if h in BB: v^=BB[h]
                else: BB[h]=v; out.append((d,z));break
    return out,bds
# coordinates of class of cycle z in H(c)
@lru_cache(None)
def coordsys(c,d):
    out,bds=hom(c)
    B={h:(v,0) for h,v in bds[d].items()}
    k=0
    for (e,z) in out:
        if e!=d: continue
        v,t=z,1<<k;k+=1
        while v:
            h=v.bit_length()-1
            if h in B: v^=B[h][0];t^=B[h][1]
            else: B[h]=(v,t);break
    return B,k
def coord(c,d,z):
    B,k=coordsys(c,d);t=0
    while z:
        h=z.bit_length()-1
        z^=B[h][0];t^=B[h][1]
    return t
def basis(c,d): return [z for e,z in hom(c)[0] if e==d]
def hmap(a,b,d): return [coord(b,d,z) for z in basis(a,d)] # columns as masks in H(b)
def betti(c,d): return coordsys(c,d)[1]
def solve(eqs,nv):
    piv={}
    for e in eqs:
        while e&((1<<nv)-1):
            h=(e&((1<<nv)-1)).bit_length()-1
            if h in piv: e^=piv[h]
            else: piv[h]=e;break
        else:
            if e>>nv&1: return False
    return True
def possible(K,L):
    """one linear map f:H(K)->H(L) with j f i = inclusion for every A<=K, A<=B>=L"""
    if K&~L==0: return True
    for d in range(0,3):
        a,b=betti(K,d),betti(L,d)
        eqs=set();nv=a*b
        for A in cs:
            if A&~K: continue
            U=A|L
            p=betti(A,d);u=betti(U,d)
            if p==0 or u==0: continue
            i1=hmap(A,K,d);j1=hmap(L,U,d);t1=hmap(A,U,d)
            for x in range(p):
                for r in range(u):
                    e=0
                    for c in range(a):
                        if i1[x]>>c&1:
                            for q in range(b):
                                if j1[q]>>r&1: e^=1<<(q+c*b)
                    e|=(t1[x]>>r&1)<<nv
                    eqs.add(e)
        if not solve(eqs,nv): return False
    return True
if __name__=="__main__":
    N={(K,L) for K in cs for L in cs if not possible(K,L)}
    extra=[(K,L) for K in cs for L in cs if K&~L and (K,L) not in N]
    print("impossible",len(N),"extra possible",len(extra))
    S=set(cs)
    # critical: K minimal, L maximal
    lower={c:[c&~(1<<i) for i in range(len(faces)) if c>>i&1 and c&~(1<<i) in S] for c in cs}
    upper={c:[c|(1<<i) for i in range(len(faces)) if not c>>i&1 and c|(1<<i) in S] for c in cs}
    C=[(K,L) for (K,L) in N if all((k,L) not in N for k in lower[K]) and all((K,l) not in N for l in upper[L])]
    print("critical",len(C))
    def nm(c): 
        fs=[faces[i] for i in range(len(faces)) if c>>i&1]
        mx=[f for f in fs if not any(g!=f and g&f==f for g in fs)]
        return "{"+",".join("".join(str(b+1) for b in range(n) if f>>b&1) for f in mx)+"}"
    for K,L in sorted(C,key=lambda p:(bin(p[0]).count('1'),p)): print(nm(K),"!<=",nm(L))
    import pickle;pickle.dump((cs,sorted(N),sorted(C)),open("d.pkl","wb"))
