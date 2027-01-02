import random,sys,time
sys.path.insert(0,'../lab')
import manifold_bars as m
from itertools import combinations
J={frozenset(e) for e in m.icosahedron()}
name='T 1 2 3 4 5 6 7 8 9 10 B'.split()
def alt(w,a,b):
    s=[x for x in w if x in (a,b)]; return s[0]!=s[1]!=s[2]!=s[3]
rnd=random.Random(5); best=None; t=time.time()
while time.time()-t<25:
    w=[]; order=list(range(12)); rnd.shuffle(order)
    for x in order:
        k=rnd.randint(0,len(w)); w[k:k]=[x,x]
        for _ in range(40):
            k=rnd.randrange(len(w)-1)
            if frozenset(w[k:k+2]) in J: w[k:k+2]=w[k:k+2][::-1]
    def gap(w): return sorted(w[i+1:].index(x)+1 for i,x in enumerate(w) if x in w[i+1:])
    cur=(gap(w)[0],gap(w)[1],gap(w)[2])
    for _ in range(300):
        k=rnd.randrange(len(w)-1)
        if frozenset(w[k:k+2]) in J:
            v=w[:]; v[k:k+2]=v[k:k+2][::-1]; g=gap(v); c=(g[0],g[1],g[2])
            if c>=cur: w,cur=v,c
    if best is None or cur>best[0]: best=(cur,w[:])
k,w=best; print(k,' '.join(name[x] for x in w), m.reduce_play(w,J))
for i in range(len(w)-1):
    if frozenset(w[i:i+2]) not in J and w[i]!=w[i+1]:
        v=w[:]; v[i:i+2]=v[i:i+2][::-1]; r=m.reduce_play(v,J)
        if r: print(i,' '.join(name[x] for x in v),'->',' '.join(name[x] for x in r))
