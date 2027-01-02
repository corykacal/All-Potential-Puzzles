# networks of arbitrary devices without interacting tunnels: can a walk from a change whether c reaches d while a cannot reach d?
import random
from collections import deque
random.seed(11)
def rnd_device():
    n=random.randint(1,4)
    # one tunnel, arbitrary nondeterministic, non reversible
    return [[[t for t in range(n) if random.random()<.35] for d in (0,1)] for s in range(n)]
def reach(src,st,net):
    seen={(src,st)};dq=deque(seen)
    while dq:
        x,f=dq.popleft()
        for i,(u,v,D) in enumerate(net):
            for d,(p,q) in enumerate(((u,v),(v,u))):
                if p==x:
                    for t in D[f[i]][d]:
                        n=(q,f[:i]+(t,)+f[i+1:])
                        if n not in seen: seen.add(n);dq.append(n)
    return seen
bad=n=links=0
for _ in range(3000):
    nv=random.randint(3,6);net=[]
    for _ in range(random.randint(2,6)):
        u,v=random.sample(range(nv),2);net.append((u,v,rnd_device()))
    st=tuple(random.randrange(len(D)) for *_,D in net)
    R={x:reach(x,st,net) for x in range(nv)}
    P={x:{y for y,_ in R[x]} for x in R}
    for a in range(nv):
        for z,f in list(R[a])[:40]:
            for c in range(nv):
                Q={y for y,_ in reach(c,f,net)}
                for d in range(nv):
                    ch=(d in P[c])!=(d in Q); links+=ch; n+=1
                    if ch and d not in P[a]: bad+=1
print("cases",n,"changes",links,"violations",bad)
