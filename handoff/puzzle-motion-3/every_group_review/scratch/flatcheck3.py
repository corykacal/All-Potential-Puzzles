# commuting test of the two translations inside PSL(3,4) and PGL(3,4) on 21 points
import itertools
from flatcheck_lib import *
M=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
pts=[]
for v in itertools.product(range(4),repeat=3):
    nz=[c for c in v if c]
    if nz and nz[0]==1: pts.append(v)
ix={p:i for i,p in enumerate(pts)}
iv=[0,1,3,2]
def norm(v):
    f=iv[next(c for c in v if c)]; return tuple(M[f][c] for c in v)
def act(m):
    out=[]
    for v in pts:
        w=[]
        for i in range(3):
            s=0
            for j in range(3): s^=M[m[i][j]][v[j]]
            w.append(s)
        out.append(ix[norm(w)])
    return bytes(out)
gens=[act(((1,1,0),(0,1,0),(0,0,1))),act(((1,2,0),(0,1,0),(0,0,1))),act(((0,0,1),(1,0,0),(0,1,0)))]
e=bytes(range(21)); S=[e]; seen={e}
for s in S:
    for g in gens:
        q=mul(s,g)
        if q not in seen: seen.add(q); S.append(q)
print('order',len(S))
left=set(S); reps=[]
while left:
    r=min(left); reps.append(r); orb=[r]; so={r}
    for s in orb:
        for g in gens:
            q=mul(mul(g,s),inv(g))
            if q not in so: so.add(q); orb.append(q)
    left-=so
print('classes',len(reps))
found=[]
for x in reps:
    x3=pw(x,3); x8=pw(x,8)
    for y in S:
        z=mul(x,y)
        if mul(x3,pw(y,3))!=pw(z,3) or z==mul(y,x): continue
        if mul(x8,pw(y,8))!=pw(z,8): continue
        found.append((x,y))
print(len(found),'noncommuting pairs')
words=[[(a[0],int(a[2:])) for a in l.split('*')] for l in open('flat_words.txt').read().split('\n')]
ok=True; ords={}
for x,y in found:
    val=[]
    for w in words:
        r=e
        for a,k in w: r=mul(r,pw(x if a=='x' else y,k))
        val.append(r)
    ok&=all(mul(u,v)==mul(v,u) for u in val for v in val); k=tuple(order(v) for v in val); ords[k]=ords.get(k,0)+1
print('translations commute in all of them:',ok,'orders',ords)
