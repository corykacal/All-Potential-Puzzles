from m import *
import itertools
def fresh(p,key=str):
    R=defaultdict(set)
    for v in p.V:
        for w in p.N[v]: R[w].add(v)
    cand=[v for v in p.V if v in p.d and p.d[v]>=p.D/2 and all(p.dd(w)<=p.d[v] or p.dd(w)==INF for w in set(p.N[v])|R[v])]
    cand.sort(key=lambda v:(-p.d[v],key(v)))
    def sol(v):
        r=set()
        while v not in p.T:
            w=min((w for w in p.N[v] if p.dd(w)==p.d[v]-1),key=key); r.add((v,w)); v=w
        return r
    kept=[]
    for v in cand:
        a=sol(v)
        if all(len(a&b)<len(a)/2 for b in kept): kept.append(a)
    return len(cand),len(kept)
h=dict(s=3,a=2,b=3,x=1,y=1,t=0)
E=[('s','a','P'),('a','b','Q'),('b','t','P'),('a','x','P'),('x','y','P')]
print(fresh(P(und(E),'s',['t'],h)))
def han(n):
    m={}
    for st in itertools.product(range(3),repeat=n):
        L=[]
        for p in range(3):
            t=[i for i in range(n) if st[i]==p]
            if t:
                i=t[0]
                for q in range(3):
                    if q!=p and all(st[j]!=q for j in range(i)): L.append((st[:i]+(q,)+st[i+1:],i))
        m[st]=L
    return m
for n in (3,4,5): print(n,fresh(P(han(n),(0,)*n,[(2,)*n])))
# 2x3 sliding tiles
def slide(R,C):
    m={}
    for st in itertools.permutations(range(R*C)):
        z=st.index(0);r,c=divmod(z,C);L=[]
        for dr,dc in((0,1),(1,0),(0,-1),(-1,0)):
            a,b=r+dr,c+dc
            if 0<=a<R and 0<=b<C:
                k=a*C+b;t=list(st);t[z],t[k]=t[k],t[z];L.append((tuple(t),st[k]))
        m[st]=L
    return m
m=slide(2,3); g=(1,2,3,4,5,0)
d=P(m,g,[(9,)]).e; far=max(d,key=d.get)
h={v:sum(v[i]!=g[i] and v[i]!=0 for i in range(6)) for v in m}
p=P(m,far,[g],h); p.report(); print(fresh(p),d[far])
p=P(m,far,[g],h,C=25); print(p.W()[far])
def two(p,parts):
    k=len(parts);best=INF
    for A in itertools.combinations(parts,k//2): best=min(best,p.switches(lambda l:l in A))
    return best
print('two',two(p,[1,2,3,4,5]))
