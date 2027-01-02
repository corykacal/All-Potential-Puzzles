from pr import *
import sys; sys.path.insert(0,'lab'); sys.dont_write_bytecode=True
import pair_gates as pg
# data only is taken from pair_gates
from itertools import permutations
def conv(g): return M([(k,path(k)) for k in g.sizes],g.studs,[[int(a>=c) for a in range(g.sizes[i])] for i,c in enumerate(g.cuts)])
for n,f in((3,pg.three_bars),(4,pg.four_bars)):
    allv=list(product((0,1),repeat=n));idx={v:i for i,v in enumerate(allv)}
    ims=[[idx[tuple(v[p[i]]^fl[i] for i in range(n))] for v in allv] for p in permutations(range(n)) for fl in product((0,1),repeat=n)]
    seen=bytearray(1<<(1<<n));cls=[]
    for m in range(1<<(1<<n)):
        if seen[m]: continue
        cls.append(m)
        bits=[i for i in range(1<<n) if m>>i&1]
        for im in ims: seen[sum(1<<im[b] for b in bits)]=1
    nc=0;bad=0;loop=0;hid=0;maxh=0
    for m in (range(256) if n==3 else cls):
        R=[allv[i] for i in range(1<<n) if m>>i&1]
        g=conv(f(R))
        if not exact(g,R): bad+=1;print('not exact',R)
        c=corner(R);nc+=(c is not None) and m in cls
        kr,lr,br=rb1(R);km,lm,bm=mb1(g)
        # components match by exactness
        pair={lm[p]:lr[g.show(p)] for p in g.poses}
        h=any(bm[a]!=br[b] for a,b in pair.items()) or kr!=km
        if c is None and h: bad+=1;print('loop without corner',R)
        if c is not None and not h: print('CORNER NO LOOP',R)
        if c is None and m in cls and max(br,default=0)>0 and kr==1: loop+=1
    print(n,'classes',len(cls),'with corner',nc,'problems',bad,'connected cornerfree classes with loop',loop,flush=True)
g=pg.cam_bank_rail();m=conv(g)
R={m.show(p) for p in m.poses}
print('cam',len(m.poses),len(R),exact(m,R),corner(R),mb1(m)[0::2],rb1(R)[0::2])
from collections import Counter
cnt={(0,0,0,0):1};d=0;goal=(1,1,0,0);fr=cnt;seen=set(cnt)
while fr and not any(m.show(p)==goal for p in fr):
    nx=Counter()
    for p,c in fr.items():
        for _,q in m.steps(p):
            if q not in seen: nx[q]+=c
    seen|=set(nx);fr=nx;d+=1
print('cam dist',d,{p:c for p,c in fr.items() if m.show(p)==goal})
