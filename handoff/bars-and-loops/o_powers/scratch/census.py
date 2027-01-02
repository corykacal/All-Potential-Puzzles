"""Independent check of the list: build each of the 38 groups, compare invariants, and confirm they are pairwise different."""
from itertools import product
from collections import Counter
def perm(*c): return c
def comp(f,g): return tuple(f[i] for i in g)
def gen(gs,mul,one):
    out=[one];seen={one}
    for x in out:
        for g in gs:
            y=mul(x,g)
            if y not in seen: seen.add(y);out.append(y)
    return out
def invariants(G,mul,one):
    order={}
    for g in G:
        n=1;h=g
        while h!=one: h=mul(h,g);n+=1
        order[g]=n
    centre=[g for g in G if all(mul(g,h)==mul(h,g) for h in G)]
    squares=Counter(mul(g,g) for g in G)
    cl=set();classes=[]
    inv={g:next(h for h in G if mul(g,h)==one) for g in G}
    for g in G:
        if g not in cl:
            c={mul(mul(h,g),inv[h]) for h in G}; cl|=c; classes.append((len(c),order[g]))
    comm=gen([mul(mul(a,b),mul(inv[a],inv[b])) for a in G for b in G],mul,one)
    # the abelianisation is described by orders of cosets
    D=set(comm); ab=Counter()
    for g in G:
        n=1;h=g
        while h not in D: h=mul(h,g);n+=1
        ab[n]+=1
    return (len(G),tuple(sorted(Counter(order.values()).items())),len(centre),tuple(sorted(Counter(order[c] for c in centre).items())),tuple(sorted(classes)),len(D),tuple(sorted(ab.items())),tuple(sorted(squares.values())))
def dih(n): # (k,s)
    return [(k,s) for k in range(n) for s in (0,1)], lambda a,b:((a[0]+(-1)**a[1]*b[0])%n,(a[1]+b[1])%2),(0,0)
def dic(n): # a^(2n)=1, x^2=a^n
    return [(k,s) for k in range(2*n) for s in (0,1)], lambda a,b:((a[0]+(-1)**a[1]*b[0]+(n if a[1] and b[1] else 0))%(2*n),(a[1]+b[1])%2),(0,0)
def cyc(n): return list(range(n)),lambda a,b:(a+b)%n,0
def prod(A,B): return [(a,b) for a in A[0] for b in B[0]],lambda x,y:(A[1](x[0],y[0]),B[1](x[1],y[1])),(A[2],B[2])
def match(A,B,f,g): P=prod(A,B); return [x for x in P[0] if f(x[0])==g(x[1])],P[1],P[2]
def sym(gs): 
    one=tuple(range(len(gs[0]))); return gen(gs,comp,one),comp,one
def semi(m,r,n): return [(u,v) for u in range(m) for v in range(n)],lambda a,b:((a[0]+pow(r,a[1],m)*b[0])%m,(a[1]+b[1])%n),(0,0)
def sl23():
    mul=lambda a,b:((a[0]*b[0]+a[1]*b[2])%3,(a[0]*b[1]+a[1]*b[3])%3,(a[2]*b[0]+a[3]*b[2])%3,(a[2]*b[1]+a[3]*b[3])%3)
    return gen([(1,1,0,1),(1,0,1,1)],mul,(1,0,0,1)),mul,(1,0,0,1)
S4=sym([(1,0,2,3),(1,2,3,0)]);A4=sym([(1,2,0,3),(0,2,3,1)])
def pauli():
    Q=dic(2); # quotient of C4 x Q8 by (2,-1): normal form with clock 0 or 1
    def mul(x,y):
        e=x[0]+y[0];q=Q[1](x[1],y[1])
        if e>=2: e-=2;q=Q[1](q,(2,0))
        return e,q
    return [(e,q) for e in (0,1) for q in Q[0]],mul,(0,(0,0))
d4=dih(4)
L={'D3':dih(3),'D5':dih(5),'D7':dih(7),'D11':dih(11),'D13':dih(13),'D4':d4,'Q8':dic(2),'A4':A4,'D6':dih(6),'Dic3':dic(3),
'D8':dih(8),'Q16':dic(4),'D4xC2':prod(d4,cyc(2)),'Q8xC2':prod(dic(2),cyc(2)),'match rot':match(d4,cyc(4),lambda a:a[1],lambda b:b%2),
'match klein':match(d4,cyc(4),lambda a:a[0]%2,lambda b:b%2),'Pauli':pauli(),'M16':semi(8,5,2),'SD16':semi(8,3,2),
'D9':dih(9),'S3xC3':prod(dih(3),cyc(3)),'S3xS3 match':match(dih(3),dih(3),lambda a:a[1],lambda a:a[1]),
'D10':dih(10),'Dic5':dic(5),'F20':semi(5,2,4),'F21':semi(7,2,3),
'S4':S4,'SL23':sl23(),'D12':dih(12),'Dic6':dic(6),'S3xC4':prod(dih(3),cyc(4)),'S3xC2xC2':prod(dih(3),prod(cyc(2),cyc(2))),'Dic3xC2':prod(dic(3),cyc(2)),
'A4xC2':prod(A4,cyc(2)),'D4xC3':prod(d4,cyc(3)),'Q8xC3':prod(dic(2),cyc(3)),'S3xC8 match':match(dih(3),cyc(8),lambda a:a[1],lambda b:b%2),
'S3xD4 match':match(dih(3),d4,lambda a:a[1],lambda a:a[0]%2)}
I={}
for k,(G,m,o) in L.items():
    assert all(m(a,b) in set(G) for a in G for b in G) and len(set(G))==len(G)
    v=invariants(G,m,o); assert v[2]<v[0],k
    I.setdefault(v,[]).append(k)
print(len(L),len(I),[v for v in I.values() if len(v)>1])
print(sorted(Counter(v[0] for v in I).items()))
