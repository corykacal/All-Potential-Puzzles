import sys,random,time
sys.path.insert(0,'lab')
from median_bars import *
exec(open('./mb4.py').read().split("seen=0")[0].split("def count")[1].join(["def count",""]))
r=random.Random(int(sys.argv[1]))
best=[];t=time.time()
while time.time()-t<100:
    T=[r.choice((2,3)) for _ in range(4)]
    con=[]
    for i in (0,1):
        for k in (2,3):
            for _ in range(r.choice((1,2,2,3))):
                con.append((i,r.choice('<>'),r.randint(1,T[i]),k,r.choice('<>'),r.randint(1,T[k])))
    P=poses(T,con)
    if not 12<=len(P)<=40: continue
    L=set(P);q=[P[0]];S={P[0]}
    while q:
        for x in steps(q.pop(),L):
            if x not in S:S.add(x);q.append(x)
    if len(S)!=len(L): continue
    if any(len({p[i] for p in P})!=T[i]+1 for i in range(4)): continue
    at={p:i for i,p in enumerate(P)}
    adj=[{at[q] for q in steps(p,L)} for p in P]
    H=halves(adj)
    b=fewest_bars(H)
    if len(b)<4: continue
    mx,p,g=max((sum(abs(a-b) for a,b in zip(p,g)),p,g) for p in P for g in P)
    c=count(L,p,g)
    f=crossing_bars(H,2,4)
    best.append(((mx,-c,len(P)),p,g,T,sorted(set(con)),sorted(map(len,adj),reverse=True)[:6]))
    best.sort(key=lambda z:z[0],reverse=True);best=best[:10]
for b in best: print(b)
