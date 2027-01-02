# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys,time,random; sys.path[:0]=['lab',sys.argv[1]]
from mini import *
S=4
# car: (horizontal, line, length). place p
lines=[(h,l,k) for h in (1,0) for l in range(S) for k in (2,3)]
def cells(c,p):
    h,l,k=c
    return frozenset((l,p+i) if h else (p+i,l) for i in range(k))
best=[]
from functools import lru_cache
CC={(c,p):sum(1<<(a*S+b) for a,b in cells(c,p)) for c in lines for p in range(S-c[2]+1)}
def solve(cars):
    R=[range(S-c[2]+1) for c in cars]
    pos=set()
    for P in product(*R):
        m=0
        for c,p in zip(cars,P):
            x=CC[c,p]
            if m&x: break
            m|=x
        else: pos.add(P)
    # multi source from goals
    far={P:0 for P in pos if P[0]==S-cars[0][2]}; l=deque(far)
    last=None
    while l:
        P=l.popleft(); last=P
        for i in range(len(P)):
            for d in(-1,1):
                Q=P[:i]+(P[i]+d,)+P[i+1:]
                if Q in pos and Q not in far: far[Q]=far[P]+1; l.append(Q)
    return (far[last] if last else -1),last,len(pos)
res=[]
for red in [(1,1,2),(1,0,2)]:
    others=[c for c in lines if c[:2]!=red[:2]]
    for n in range(1,7):
        for o in combinations(others,n):
            if len({c[:2] for c in o})<n: continue
            d,st,np_=solve((red,)+o)
            res.append((d,-sum(2 if c[2]==2 else 1 for c in (red,)+o),n+1,st,np_,(red,)+o))
res.sort(key=lambda r:(-r[0],-r[1]))
for r in res[:6]: print(r)
for pl in range(3,13):
    q=[r for r in res if -r[1]==pl]
    if q: print(pl,q[0][0],q[0][2],q[0][3],q[0][4],q[0][5])
