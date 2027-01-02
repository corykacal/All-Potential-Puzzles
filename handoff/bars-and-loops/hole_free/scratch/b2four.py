import sys,random
sys.path.insert(0,'/home/user/swarm/hole_free/lab')
from itertools import combinations
from collections import Counter
import test_hole_free_bars as T, hole_free_bars as B
rng=random.Random(int(sys.argv[1]));c=Counter();eq=0
for _ in range(int(sys.argv[2])):
    sizes=tuple(rng.randint(3,4) for _ in range(4));ch=rng.choice((.85,.9,.95))
    rules={(i,j):T.random_face(rng,sizes[i],sizes[j],rng.choice((ch,ch,1))) for i,j in combinations(range(4),2)}
    P=B.legal((sizes,rules))
    if not P: continue
    b=T.betti(P);h={k:T.holes(r) for k,r in rules.items()}
    s=sum(h[0,k]*h[tuple(sorted({1,2,3}-{k}))] for k in (1,2,3))
    assert b[2]<=s and not any(b[3:]),(sizes,rules,b,s)
    c[b[2],s]+=1
print(sorted(c.items()))
