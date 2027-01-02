"""rule level check of the two-token lock. G: dict colour -> (centre, set of leaves)"""
import random, sys
from itertools import product
def states(nc,nl,stars):
    adj=[0]*nc
    for c,S in stars:
        for x in S: adj[c]|=1<<x
    good=[(P,Q) for P in range(1<<nc) for Q in range(1<<nl) if all(Q&~adj[c]==0 for c in range(nc) if P>>c&1)]
    out={}
    for a in good:
        for b in good:
            for f in (0,1):
                t=(a,b)[f]
                if not(t[0] and t[1]): continue
                P=a[0]|b[0];Q=a[1]|b[1]
                D=frozenset(i for i,(c,S) in enumerate(stars) if P>>c&1 and any(Q>>x&1 for x in S))
                assert D
                out[a[0],a[1],b[0],b[1],f]=D
    return out
def check(nc,nl,stars):
    """(connected for all Y?, near ok?)"""
    st=states(nc,nl,stars);k=len(stars)
    bits=[nc,nl,nc,nl,1]
    ok=True
    for Y in range(1,1<<k):
        Ys={i for i in range(k) if Y>>i&1}
        left={s for s,d in st.items() if d<=Ys}
        if not left: return False
        stack=[left.pop()]
        while stack:
            s=stack.pop()
            for a in range(5):
                for b in range(bits[a]):
                    t=s[:a]+(s[a]^(1<<b),)+s[a+1:]
                    if t in left: left.discard(t);stack.append(t)
        if left: ok=False;break
    return ok
def cond(stars):
    adj={}
    for c,S in stars: adj.setdefault(c,set()).update(S)
    return all(c==d or not S<=adj[d] for c,S in stars for d in adj)
if __name__=="__main__":
    rnd=random.Random(1);cnt={}
    for _ in range(int(sys.argv[1])):
        nc,nl=rnd.choice([(2,3),(2,4),(3,3),(3,4),(2,5)])
        stars=[]
        for c in range(nc):
            L=[x for x in range(nl) if rnd.random()<.6];rnd.shuffle(L)
            while L:
                t=rnd.choice([1,2,2,3]);stars.append((c,frozenset(L[:t])));L=L[t:]
        if not 2<=len(stars)<=6: continue
        r=(cond(stars),check(nc,nl,stars));cnt[r]=cnt.get(r,0)+1
    print(cnt)
