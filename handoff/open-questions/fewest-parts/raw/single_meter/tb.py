# facts on two-bridge groups used for three holes
from math import gcd
def relator(p,q):
    # Schubert form: G=<a,b | w a = b' w>; knot: p odd,q odd
    eps=[1 if (i*q//p)%2==0 else -1 for i in range(1,p)]
    return eps
def alex(p,q):
    # knot p odd, q odd: <a,b| a w = w b>, w=b^e1 a^e2 ... a^e_{p-1}
    e=relator(p,q)
    w=[('b' if i%2==0 else 'a',e[i]) for i in range(p-1)]
    rel=[('a',1)]+w+[('b',-1)]+[(x,-s) for x,s in reversed(w)]
    # fox derivative wrt a, abelianised a,b->t
    from collections import defaultdict
    d=defaultdict(int); k=0
    for x,s in rel:
        if s==1:
            if x=='a': d[k]+=1
            k+=1
        else:
            k-=1
            if x=='a': d[k]-=1
    assert k==0
    ks=[j for j in d if d[j]]; lo=min(ks)
    return [d.get(j,0) for j in range(lo,max(ks)+1)]
for p in range(3,40,2):
    for q in range(1,p,2):
        if gcd(p,q)>1: continue
        D=alex(p,q)
        assert D==D[::-1] or D==[-x for x in D[::-1]]
        assert abs(sum(D))==1 and abs(sum(x*(-1)**i for i,x in enumerate(D)))==p, (p,q,D)
        assert len(D)%2==1 and len(D)>=3
print("ok",alex(3,1),alex(5,3))
