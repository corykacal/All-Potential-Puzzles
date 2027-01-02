import sys,random
from plates2 import test
P=int(sys.argv[1]);n=int(sys.argv[2]);random.seed(int(sys.argv[3]))
bad=0
for _ in range(n):
    d=random.choice([.25,.35,.5,.65])
    L=0
    for s in range(1<<P):
        if random.random()<d: L|=1<<s
    k=random.randint(1,3);g=random.getrandbits(k)
    G=lambda s,k=k,g=g:(s&((1<<k)-1))==g
    r=test(P,L,G)
    if r: bad+=1; print(P,k,g,bin(L),r); break
print('bad',bad)
