from math import gcd, prod
from itertools import combinations
def d(T): return 2*T-1 if T>0 else -2*T
def cen(T,m):
    r=T%m
    return r-m if r>(m-1)//2 else r
def pad(z,n):
    z=cen(z,n); return 2*z-1 if z>0 else -2*z
def check(ns):
    M=prod(ns); N=[M//n for n in ns]; H=max(N); L=min(N)
    Ws={}; best=None; mx=0; opt=[]
    for T in range(-(M-1)//2,(M-1)//2+1):
        F=d(T); z=[cen(T,x) for x in N]; W=max(map(d,z)); mx=max(mx,F-W)
        assert F-W<=M-H
        home=any(T%n==0 for n in ns)
        if F-W==M-H:
            Ws.setdefault(W,[]).append((T,home))
        if not home and F>W: opt.append((W,-F,T,F/W))
    assert mx==M-H
    if max(ns)<2*min(ns):
        D=(H-L)//2
        assert sorted(Ws)==list(range(D,H)),(ns,sorted(Ws)[:3],D,H)
        assert all(len(v)==1 for v in Ws.values())
        sv=[W for W in sorted(Ws) if any(not h for _,h in Ws[W])]
        assert sv
        return sv[0]-D
# BFS check of distance with f,g on pads
def act(i,l,n):
    if l=='f': j=i^1
    else: j=((i-1)^1)+1 if i else 0
    return j if j<n else i
def bfs(ns):
    s=(0,)*len(ns); D={s:0};F=[s];C={s:1}
    while F:
        G=[]
        for x in F:
            for l in 'fg':
                y=tuple(act(i,l,n) for i,n in zip(x,ns))
                if y not in D: D[y]=D[x]+1;C[y]=0;G.append(y)
                if D[y]==D[x]+1: C[y]+=C[x]
        F=G
    return D,C
c=0;mxs=0
for k in(2,3,4):
    for ns in combinations(range(3,26 if k<4 else 18,2),k):
        if all(gcd(a,b)==1 for a,b in combinations(ns,2)) and prod(ns)<40000:
            r=check(ns); c+=1
            if r: mxs=max(mxs,r)
            if prod(ns)<2000:
                D,C=bfs(ns); M=prod(ns); assert len(D)==M and set(C.values())=={1}
                for T in range(-(M-1)//2,(M-1)//2+1): assert D[tuple(pad(T,n) for n in ns)]==d(T)
print('size sets',c,'max skip',mxs)
for m in range(5,32,2):
    ns=(m-2,m,m+2);M=prod(ns);N=[M//n for n in ns];opt=[]
    for T in range(-(M-1)//2,(M-1)//2+1):
        if any(T%n==0 for n in ns): continue
        F=d(T);W=max(d(cen(T,x)) for x in N)
        if F>W: opt.append((W,-F,T))
    a=sorted(opt)[:2]; b=sorted(opt,key=lambda x:x[1]/x[0])[:2]
    T=a[0][2]; assert tuple(pad(T,n) for n in ns)==(2,1,2) and b[0][2]==T and a[0][:2]!=a[1][:2] and b[1][1]/b[1][0]>b[0][1]/b[0][0]
    assert a[0][0]==2*m+1
print('triples ok to 31; m=5 F,W',-sorted([(0,0)])[0][0])
print(check((9,11,13,17)))
