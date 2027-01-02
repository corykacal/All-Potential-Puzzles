from sat4 import links,components,euler
from itertools import product
def machine(sizes,bad):
    return [p for p in product(*[range(s) for s in sizes]) if not any((p[i],p[j]) in B for (i,j),B in bad.items())]
def rep(P,sizes):
    cs=components(P); out=[]
    for c in cs:
        lk=links(c,sizes); ok=all(len(lk[p][0])==1 and lk[p][1] and len(lk[p][0][0])>=4 for p in c)
        out.append((len(c),euler(c),ok))
    return out
# bars 1..5 -> 0..4 ; rules
bad={(0,2):{(1,1)},(1,3):{(1,1)},(1,2):{(0,0)},(1,4):{(2,1)},(2,4):{(2,1)}}
print(rep(machine([3]*5,bad),[3]*5))
# general genus: bar 3 (index 2) long, ring(1,3): bar1 in 0..2, bar3 in 0..m, interior of both forbidden
def genus(g):
    h=g-1                       # holes wanted
    odd=h%2; k=h//2
    # centres on bar 3: 0 if odd (one hole), then interior centres (two holes each)
    cs=([0] if odd else []); nxt=(4 if odd else 2)
    for _ in range(k): cs.append(nxt); nxt+=4
    m=max(cs)+2
    sizes=[3,3,m+1,3,3]
    Y={c+d for c in cs for d in (-1,0,1)}
    bad={(0,2):{(1,z) for z in range(1,m)},(1,3):{(1,1)},(1,2):{(0,c) for c in cs},(1,4):{(2,1)},(2,4):{(z,1) for z in range(m+1) if z not in Y}}
    return sizes,bad
for g in range(2,12):
    s,b=genus(g); print(g,s,rep(machine(s,b),s),sum(len(x) for x in b.values()))
