"""Exact finite checks for NOTE.md (A1). Usage: python3 -B A1_check.py
Example: two commuting one-way commands a:(0,y)->(1,y), b:(x,0)->(x,1), one square 2-cell.
K0 = 3x3 grid of triangulated squares; Q0 = its quotient torus."""
from itertools import combinations
from math import gcd
N=3
V=[(x,y) for x in range(N+1) for y in range(N+1)]
T=[]
for x in range(N):
    for y in range(N):
        T+= [frozenset([(x,y),(x+1,y),(x+1,y+1)]), frozenset([(x,y),(x,y+1),(x+1,y+1)])]
E=sorted({frozenset(c) for t in T for c in combinations(sorted(t),2)},key=sorted)
F={1:[frozenset([v]) for v in V],2:E,3:T}
lam=lambda f: frozenset((x%N,y%N) for x,y in f)
Q={i:sorted({lam(f) for f in F[i]},key=sorted) for i in F}
# simplicial, injective on simplices, injective on triangles, locally injective on closed stars
assert all(len(lam(f))==i for i in F for f in F[i])
assert len(Q[3])==len(F[3]) and [len(Q[i]) for i in(1,2,3)]==[9,27,18]
for v in F[1]:
    for i in (2,3):
        s=[lam(f) for f in F[i] if v<f]; assert len(s)==len(set(s))
print("lambda: faces K0",[len(F[i]) for i in F],"Q0",[len(Q[i]) for i in Q],"locally injective")
# spur images are never chains in Q0
b12=b23=0
for v3 in T:
    for v1 in F[1]:
        if v1<v3:
            for v2 in E:
                if v2<v3 and not v1<v2: assert not lam(v1)<lam(v2); b12+=1
                if v1<v2 and not v2<v3: assert not lam(v2)<lam(v3); b23+=1
print("possible spur label triples with non-chain controller image: 12-type",b12,"23-type",b23)
# exact directions (integers over common denominator P)
P=1000003; s=71
def nxt():
    global s
    s=(s*s+17)%P; return s
def ray(i):
    r=[nxt() for _ in range(3)]; r[i-1]=P; return tuple(r)
U={(i,f):ray(i) for i in(1,2,3) for f in F[i]}
W={(i,c):ray(i) for i in(1,2) for c in Q[i]}
sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
def cross0(a,b): return all(a[i]*b[j]==a[j]*b[i] for i in range(3) for j in range(i))
n=0
for i in (1,2):
    for v in F[i]:
        for c in Q[i]:
            d=sub(U[i,v],W[i,c]); assert any(d)
            for z in F[i]:
                if z==v and c==lam(v): continue
                assert not cross0(d,sub(U[i,z],W[i,lam(z)])); n+=1
print("controller synchronisation exclusions checked:",n)
def det(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
rat={}
for i,j in ((1,2),(1,3),(2,3)):
    act,riv,cnt=set(),set(),0
    good=[(a,b) for a in F[i] for b in F[j] if a<b]
    for a,b in good:
        A,B=U[i,a],U[j,b]
        for v in F[i]:
            if v==a: continue
            dv=det(A,B,U[i,v]); assert dv
            for w in F[j]:
                if w==b or v<w: continue
                dw=det(A,B,U[j,w]); assert dw
                if dv*dw<0: continue
                p,q=abs(dw),abs(dv)            # t_i:t_j, p*Uv-q*Uw = x A - y B up to scale
                pt=tuple(p*x-q*y for x,y in zip(U[i,v],U[j,w]))
                den=det(A,B,U[i,v]); x=det(pt,B,U[i,v]); y=-det(A,pt,U[i,v])
                if x*den<=0 or y*den<=0: continue
                g=gcd(p,q); act.add((p//g,q//g)); x,y=abs(x),abs(y); g=gcd(x,y); riv.add((x//g,y//g)); cnt+=1
    assert act.isdisjoint(riv); rat[i,j]=(act,riv)
    print("pair",i,j,"records",cnt,"actual/rival ratios",len(act),len(riv),"disjoint")
# no-go: polygon metrics violate the four-point condition for every strictly increasing F
for m in range(4,200):
    d=lambda a,b:min((a-b)%m,(b-a)%m)
    k=m//2; x,y,z,w=0,1,k,k+1
    big=sorted([d(x,z),d(y,w)]); 
    for o in (sorted([d(x,y),d(z,w)]),sorted([d(y,z),d(x,w)])):
        assert o[0]<=big[0] and o[1]<=big[1] and o!=big   # dominated => strictly smaller F-sum
print("four-point violation for m-gons, 4<=m<200")
