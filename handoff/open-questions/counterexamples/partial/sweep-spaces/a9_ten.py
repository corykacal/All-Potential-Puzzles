import itertools
fix='019 056 067 123 134 147 159 167 168 248 257 268 279 369 378 379 469 489'.split()
X=['012 089 158 259','018 029 125 589'];Y=['038 047 345 578','034 078 358 457'];Z=['023 045 246 356','024 035 236 456']
def elim(v):
    b={}
    for x in v:
        while x:
            h=x.bit_length()-1
            if h in b:x^=b[h]
            else:b[h]=x;break
    return len(b)
E=list(itertools.combinations(range(10),2));ix={e:i for i,e in enumerate(E)}
def rank(T):
    T=[tuple(map(int,t)) for t in T]
    deg=[0]*45
    for a,b,c in T:
        for e in((a,b),(b,c),(a,c)):deg[ix[e]]+=1
    assert set(deg)=={2} and len(set(T))==30
    rows=[1<<ix[a,b]|1<<ix[b,c]|1<<ix[a,c] for a,b,c in T]
    # cocycles = nullspace
    piv={}
    for r in rows:
        for p,q in piv.items():
            if r>>p&1:r^=q
        if r:
            p=r.bit_length()-1
            for k in piv:
                if piv[k]>>p&1:piv[k]^=r
            piv[p]=r
    null=[]
    for f in range(45):
        if f in piv: continue
        v=1<<f
        for p,q in piv.items():
            if q>>f&1:v|=1<<p
        null.append(v)
    M=[sum((sum((u>>ix[a,b]&1)&(w>>ix[b,c]&1) for a,b,c in T)&1)<<j for j,w in enumerate(null)) for u in null]
    return elim(M)
for x,y,z in itertools.product((0,1),repeat=3): print(x,y,z,rank(fix+X[x].split()+Y[y].split()+Z[z].split()),1+x+2*y+3*z)
t='012 019 023 034 045 056 067 078 089 123 134 148 157 159 167 168 246 247 258 259 268 279 356 357 369 378 389 458 469 479'.split()
u=[a for a in t if a not in('123','148','247','378')]+['124','138','237','478']
print('single trade',rank(t),rank(sorted(u)))
