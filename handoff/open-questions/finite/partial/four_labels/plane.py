import itertools
T=[(1,2,3),(1,3,4),(1,4,5),(1,5,6),(1,2,6),(2,3,5),(3,4,6),(2,4,5),(3,5,6),(2,4,6)]
T=sorted(tuple(x-1 for x in t) for t in T)
from collections import Counter
c=Counter(e for t in T for e in itertools.combinations(t,2));print(len(c),set(c.values()))
# choose signs so that the boundary is divisible by 2 : any signs give even? each edge in two triangles => coefficient 0 or +-2
E=sorted(c)
def bd(s):
    d={e:0 for e in E}
    for (a,b,cc),x in zip(T,s):
        d[b,cc]+=x;d[a,cc]-=x;d[a,b]+=x
    return d
d=bd([1]*10);print(d)
h={e:d[e]//2%2 for e in E}
for x in range(1<<15):
    P={e for i,e in enumerate(E) if x>>i&1}
    if all(sum(e in P for e in itertools.combinations(t,2))%2==0 for t in T) and sum(h[e] for e in P)%2==1:
        print("parity",sorted(P));break
s=open("NaturalMeters.lean").read()
s=s.replace("  PLANE","  ["+", ".join("(%d,%d,%d,1)"%t for t in T)+"]").replace("PARITY","([%s] : List (Nat × Nat))"%", ".join("(%d,%d)"%e for e in sorted(P)))
open("NaturalMeters.lean","w").write(s)
