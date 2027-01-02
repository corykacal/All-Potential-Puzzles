"""How many slides of shown plates one move of the puzzle costs in latchBox (N = 3, latch rule `Latch`).
Hidden slides of rods are free. By rules_same and slides_iff every legal single change of a shown plate can be played."""
from collections import deque
N=3
def legal(s,Z):
    l,r,q,b=s[:3],s[3:6],s[6],s[7]
    return (any(l) and any(r) and all(not(l[u] and r[v]) or u==v or (u,v) in Z for u in range(3) for v in range(3))
        and (q or sum(l)==1) and (not q or sum(r)==1) and (not b or all(l[v] or not r[v] for v in range(3))))
def seen(s): return (s[3:6] if s[6] else s[:3]).index(1)
def dist(s0,Z):
    D={s0:0};Q=deque([s0])
    while Q:
        s=Q.popleft()
        for i in range(8):
            t=s[:i]+(1-s[i],)+s[i+1:]
            if legal(t,Z) and not(s[6] and not t[6] and not s[7]) and t not in D: D[t]=D[s]+1;Q.append(t)
    return D
calm=lambda u: tuple(int(i==u) for i in range(3))*2+(0,0)
Z={(0,1),(1,2),(2,0)}
D=dist(calm(0),Z)
print('calm 0 to calm 1:',D[calm(1)],' calm 0 to any state showing 1:',min(d for s,d in D.items() if seen(s)==1))
print('idle loop: latch in, button in, latch out, button out shows 0 all the time')
one=[(u,v) for u in range(3) for v in range(3) if u!=v]
for Z2 in ({(0,1)},set(one)):
    D=dist(calm(0),Z2); print(sorted(Z2), D.get(calm(1)), sorted({seen(s) for s in D}))
