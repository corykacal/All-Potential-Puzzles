import itertools, sys
sys.argv=['x']
from few_bodies import betti
best=[]
V=list(itertools.product((0,1),repeat=4))
for w in range(7,13):
    hit=None
    for S in itertools.combinations(V,w):
        s=set(S)
        # quick euler: chi = -1
        e=sum(1 for a,b in itertools.combinations(S,2) if sum(x!=y for x,y in zip(a,b))==1)
        if w-e>-1: continue
        b,c=betti(4,lambda x:x in s)
        b=b+[0]*(3-len(b))
        if b[0]==1 and b[1]==2 and not any(b[2:]):
            hit=(S,b,c);break
    print(w,hit)
# named rules
for name,f in (("weight 1..2",lambda x:1<=sum(x)<=2),("weight 1..3",lambda x:1<=sum(x)<=3),("two blocks path",lambda x: x not in ())):
    print(name,betti(4,f))
