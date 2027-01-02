from tok import *; from exp3 import dirtypes,solvable,deadends,idle_everywhere_somewhere
from exp1 import revtypes
import random
T=[t for n in (1,2,3) for t in dirtypes(n) if solvable(t) and not deadends(t) and not idle_everywhere_somewhere(t)]
T+=[t for t in revtypes(4,True) if not idle_everywhere_somewhere(t)]
print(len(T)); F={}
for t in T:
    F[t]=factors(t); assert prod_all(F[t])==t,(t,F[t])
    for f in F[t]: assert factors(f)==[f]
print("composite",sum(len(f)>1 for f in F.values()))
random.seed(1); c=0
for _ in range(20000):
    a,b=random.choice(T),random.choice(T); p=product(a,b); c+=1
    assert factors(p)==sorted(F[a]+F[b]),(a,b)
print("random pairs ok",c)
