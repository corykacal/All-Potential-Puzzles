# the same test inside PSL(3,3) on 13 points
import itertools
from flatcheck_lib import *
F=3
pts=[]
for v in itertools.product(range(3),repeat=3):
    nz=[c for c in v if c]
    if nz and nz[0]==1: pts.append(v)
ix={p:i for i,p in enumerate(pts)}
def norm(v):
    f=next(c for c in v if c); return tuple((c*f)%3 for c in v)   # f*f=1 mod 3
def act(m): return bytes(ix[norm(tuple(sum(m[i][j]*v[j] for j in range(3))%3 for i in range(3)))] for v in pts)
g1=act(((1,1,0),(0,1,0),(0,0,1))); g2=act(((0,0,1),(1,0,0),(0,1,0)))
e=bytes(range(13)); S=[e]; seen={e}
for s in S:
    for g in (g1,g2):
        q=mul(s,g)
        if q not in seen: seen.add(q); S.append(q)
print('order',len(S))
# class representatives
left=set(S); reps=[]
while left:
    r=min(left); reps.append(r)
    orb=[r]; so={r}
    for s in orb:
        for g in (g1,g2):
            q=mul(mul(g,s),inv(g))
            if q not in so: so.add(q); orb.append(q)
    left-=so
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
ok=True; ords=set()
for x,y in found:
    val=[]
    for w in words:
        r=e
        for a,k in w: r=mul(r,pw(x if a=='x' else y,k))
        val.append(r)
    ok&=all(mul(u,v)==mul(v,u) for u in val for v in val); ords.add(tuple(order(v) for v in val))
print('translations commute in all of them:',ok,'orders',sorted(ords)[:10])
