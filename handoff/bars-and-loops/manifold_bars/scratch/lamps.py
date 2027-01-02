import random,sys
sys.path.insert(0,'../lab')
import manifold_bars as m
from itertools import combinations
J={frozenset(e) for e in m.icosahedron()}
name='T 1 2 3 4 5 6 7 8 9 10 B'.split()
def alt(w,a,b):
    s=[x for x in w if x in (a,b)]; return s[0]!=s[1]!=s[2]!=s[3]
rnd=random.Random(2); best=None
for trial in range(4000):
    w=[]; order=list(range(12)); rnd.shuffle(order)
    for x in order:
        k=rnd.randint(0,len(w)); w[k:k]=[x,x]
        for _ in range(60):
            k=rnd.randrange(len(w)-1)
            if frozenset(w[k:k+2]) in J: w[k:k+2]=w[k:k+2][::-1]
    gap=min(w[i+1:].index(x)+1 for i,x in enumerate(w) if x in w[i+1:])
    score=sum(alt(w,a,b) for a,b in combinations(range(12),2) if frozenset((a,b)) in J)
    key=(min(gap,4),score)
    if best is None or key>best[0]: best=(key,w[:])
k,w=best; print(k,' '.join(name[x] for x in w), m.reduce_play(w,J))
# twins by exchanging two neighbouring unjoined flips
for i in range(len(w)-1):
    if frozenset(w[i:i+2]) not in J and w[i]!=w[i+1]:
        v=w[:]; v[i:i+2]=v[i:i+2][::-1]; r=m.reduce_play(v,J)
        if r: print(i,' '.join(name[x] for x in v),'->',' '.join(name[x] for x in r))
