import random,sys,time
from marble_logic import *
rng=random.Random(7)
t=time.time()
for (n,g,k) in [(1,5,12),(2,3,12),(2,4,10),(2,5,5),(3,2,4)]:
    mx=0;bad=0;wor=(0,0)
    for _ in range(k):
        gates,out=random_circuit(rng,n,g)
        m,c,f=check_circuit(n,gates,out); mx=max(mx,c); bad+=bool(f); wor=tuple(map(max,wor,m.worst()))
    print(n,g,k,bad,mx,wor,round(time.time()-t),flush=True)
mx=0;bad=0
for _ in range(30):
    n=rng.randint(4,6); cl=random_clauses(rng,n,rng.randint(4,6))
    m,c,f=check_clauses(n,cl); mx=max(mx,c); bad+=bool(f)
print('clauses',bad,mx,round(time.time()-t))
