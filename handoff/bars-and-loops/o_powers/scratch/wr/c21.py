# two blocks of seven slots; X,Y swap the blocks
def comp(f,g): return tuple(f[i] for i in g)
def inv(f):
    o=[0]*len(f)
    for i,j in enumerate(f): o[j]=i
    return tuple(o)
def pw(f,n):
    o=tuple(range(len(f)))
    for _ in range(n): o=comp(o,f)
    return o
def order(f):
    n,g=1,f
    e=tuple(range(len(f)))
    while g!=e: g=comp(g,f); n+=1
    return n
m=7;g=2;gi=4
# slot (b,p)-> b*7+p . X(p1,p2)=(p2+1,p1+1): value map on pairs; as permutation of slots: slot in block 2 with p goes to block 1 with p+1
X=[0]*14;Y=[0]*14
for p in range(7):
    X[7+p]=(p+1)%7; X[p]=7+(p+1)%7
    Y[7+p]=(2*p-2)%7; Y[p]=7+(4*p-1)%7
X=tuple(X);Y=tuple(Y)
Zi=comp(X,Y);Z=inv(Zi)
print("X",X,"Y",Y,"orders",order(X),order(Y),order(Z))
S={}
for t in range(0,84):
    d=comp(comp(pw(X,t),pw(Y,t)),pw(Z,t))
    S.setdefault(d,[]).append(t)
E={d for d,ts in S.items() if any(t%2==0 for t in ts)}
print(len(S),len(E))
closed=all(comp(a,b) in E for a in E for b in E)
print("closed",closed, sorted(order(d) for d in E))
for t in range(0,10): print(t, comp(comp(pw(X,t),pw(Y,t)),pw(Z,t)))
