# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys,time,random
from itertools import product
from collections import deque
random.seed(int(sys.argv[1])); T=float(sys.argv[2]); L=3
C=list(product((-1,0),repeat=3))
bars=[set((x,y,z) for x in range(-L,L) for y in(-1,0) for z in(-1,0)),
      set((x,y,z) for y in range(-L,L) for x in(-1,0) for z in(-1,0)),
      set((x,y,z) for z in range(-L,L) for y in(-1,0) for x in(-1,0))]
D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
add=lambda a,b:(a[0]+b[0],a[1]+b[1],a[2]+b[2]); sub=lambda a,b:(a[0]-b[0],a[1]-b[1],a[2]-b[2])
def conn(s):
    s=set(s); t=[s.pop()]
    while t:
        a=t.pop()
        for d in D:
            b=add(a,d)
            if b in s: s.discard(b); t.append(b)
    return not s
def analyse(P,cap=80):
    hit=[[None]*3 for _ in range(3)]
    bad={}
    for i in range(3):
        for j in range(3):
            if i!=j: bad[i,j]={sub(b,a) for a in P[i] for b in P[j]}   # displacement of i rel j that collide
    def ok(s): return sub(s[0],s[1]) not in bad[0,1] and sub(s[0],s[2]) not in bad[0,2] and sub(s[1],s[2]) not in bad[1,2]
    z=(0,0,0); st=(z,z,z)
    if not ok(st): return None
    def norm(s): return tuple(sub(a,s[0]) for a in s)
    def free(s):
        for i in range(3):
            j,k=[q for q in range(3) if q!=i]
            for d in D:
                a=s[i]
                for _ in range(9):
                    a=add(a,d)
                    if sub(a,s[j]) in bad[i,j] or sub(a,s[k]) in bad[i,k]: break
                else: return True
        return False
    if free(st): return None
    far={st:0}; q=deque([st]); g={}; opens=None
    while q:
        s=q.popleft(); g[s]=set()
        for i in range(3):
            for d in D:
                t=list(s); t[i]=add(t[i],d); t=norm(t)
                if not ok(t): continue
                if free(t):
                    g[s].add('open'); 
                    if opens is None: opens=far[s]+1
                    continue
                g[s].add(t)
                if t not in far: far[t]=far[s]+1; q.append(t)
        if len(far)>cap: return None
    return (opens or 0),len(far),g
best={}
t0=time.time()
while time.time()-t0<T:
    own={c:random.choice((0,1,2,0,1,2,3)) for c in C}
    P=[{v for v in bars[i] if v not in own or own[v]==i} for i in range(3)]
    for i in range(3):   # a few more cuts next to the middle
        for v in list(P[i]):
            if max(v[i],-1-v[i])==1 and random.random()<.3: P[i].discard(v)
    if not all(conn(p) for p in P): continue
    r=analyse(P)
    if r and r[0]>0:
        k=r[0]
        if k not in best or r[1]<best[k][0]:
            best[k]=(r[1],[sorted(bars[i]-P[i]) for i in range(3)])
for k in sorted(best): print(k,best[k][0],best[k][1] if k>=max(best)-1 else '')
