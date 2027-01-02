import itertools, random
from fractions import Fraction as F
from trav import travel
from rails import price_range, strict, bill, words
A={'z':[(6,24),(0,0)],'x1':[(12,18),(6,6)],'x2':[(18,24),(12,12)],'y':[(24,25),(18,19)]}
B={'z':[(2,4),(2,7),(2,13)],'x1':[(10,11),(4,7),(4,7)],'x2':[(10,11),(13,14),(7,13)],'y':[(10,11),(13,14),(19,20)]}
L=['z','x1','x2','y'];f=lambda T,w:sum(travel(w,[T[l][i] for l in L]) for i in range(len(T['z'])))
n=0
for m in(1,3,5,7):
    for w in itertools.product(range(4),repeat=m):
        if all(a!=b for a,b in zip(w,w[1:])): assert f(A,w)==f(B,w);n+=1
w=(0,2,3,1,0);print('tables agree',n,[travel(w,[T[l][i] for l in L]) for T in(A,B) for i in range(len(T['z']))])
# forced support and width for the family: price interval must be a single value with positive widths, A_i pairwise incomparable
def fam(n):
    N=n+2;Z=[]
    Z.append((0,)*N)
    for i in range(n+1): Z.append(tuple(2 if k<=i else 0 for k in range(N)))
    for i in range(n+1): Z.append(tuple((1 if k in(0,i) else 2 if 0<k<i else 0) for k in range(N)))
    return Z
def runs(p,w):
    last=2;c=0
    for x in w:
        if p[x]==1:continue
        c+=p[x]==0 and last!=0;last=p[x]
    return c
for n in(1,2):
    W=words(n+2);b={w:len(w)+2+sum(runs(p,w) for p in fam(n)) for w in W}
    r=price_range(n+2,b,W,False);rp=price_range(n+2,b,W,True)
    S=fam(n);arrow=lambda p,q:p!=q and all(x<=y for x,y in zip(p,q)) and not any(x==0 and y==2 for x,y in zip(p,q))
    R={(p,q) for p in S for q in S if p==q or arrow(p,q)}
    for k in S:
        for p in S:
            for q in S:
                if (p,k) in R and (k,q) in R:R.add((p,q))
    wd=max(k for k in range(1,len(S)+1) for c in itertools.combinations(S,k) if all((p,q) not in R and (q,p) not in R for p,q in itertools.combinations(c,2)))
    print('n',n,'price',[round(x,6) for x in r[:2]],'pins',[round(x,6) for x in rp[:2]],'width',wd)
rnd=random.Random(9);W=words(3);c=[0,0,0]
for _ in range(900):
    box=[]
    o=rnd.sample(range(3),3); lo=[0]*3;x=rnd.choice([1,2])
    for i in o: lo[i]=x;x+=rnd.choice([2,3])
    box.append((rnd.choice([.5,1]),[(l,l+1) for l in lo]))
    if rnd.random()<.5:
        # two partial separators instead
        o=rnd.sample(range(3),3); box=[(1,[(1,2) if i==o[0] else (3,4) for i in range(3)]),(1,[(3,4) if i==o[1] else (1,2) if i==o[2] else (1,4) for i in range(3)])]
    for _ in range(rnd.randint(0,2)):
        iv=[]
        for i in range(3): l=rnd.randint(0,3);iv.append((l,l+rnd.randint(1,3)))
        box.append((rnd.choice([.5,1,1.5]),iv))
    P=rnd.choice([.5,1,2]);b=bill(box,P,W);r=price_range(3,b,W,False);c[0]+=1
    assert r and r[0]-1e-6<=P<=r[1]+1e-6
    if r[1]-r[0]>1e-6:c[1]+=1;assert r[0]<1e-6,(box,P,r)
    else:c[2]+=1
print('three labels',c)
