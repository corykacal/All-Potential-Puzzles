import sys,random
sys.path.insert(0,'/home/user/swarm/longest_plays/lab'); sys.path.insert(0,'/home/user/swarm/longest_plays/scratch')
from longest_plays import used
from four import flood
def reduce(P,k,rng):
    n=len(P[0]); u=used(P)
    bad={(j,i,b,a) for i in range(n) for j in range(i) for a in range(k) for b in range(k) if (i,j,a,b) not in u}
    L=len(P)-1; order=list(bad); rng.shuffle(order)
    for x in order:
        d,_=flood(bad-{x},P[0],k)
        if d.get(P[-1])==L: bad=bad-{x}
    return bad
rng=random.Random(1); best=None
for line in open('all34.txt'):
    T=[tuple(map(int,w)) for w in line.split(':')[1].split()]
    for _ in range(3):
        b=reduce(T,4,rng)
        d,deg=flood(b,T[0]); 
        key=(len(b),deg,len(d))
        if best is None or key<best[0]: best=(key,b,T); print(key,sorted(b),T[0],T[-1])
