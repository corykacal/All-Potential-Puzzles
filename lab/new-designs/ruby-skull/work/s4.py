from s3 import *
rows=[]
for m in range(1<<13):
    if m>>5&1 or m>>6&1: continue   # no outer bottom row
    if (m>>8&1) or (m>>10&1): continue
    A=board(m)
    if not connected(A): continue
    S,far=full(A)
    if not far: continue
    b=max(far.values()); ne=sum(len(v) for v in A.values())//2
    sym={}
    for p in [('bl','br'),('BL','BR'),('uBL','uBR'),('oBL','oBR'),('L','R')]:
        if all(x in A for x in p):
            v=[far.get((tuple(sorted(p)),c)) for c in itertools.product((0,1),repeat=2)]
            sym[p[0]]=v
    rows.append((len(S)-len(far),len(S),ne,b,m,[op[k] for k in range(10) if m>>k&1]+[si[k] for k in range(3) if m>>(10+k)&1],sym))
rows.sort(key=lambda r:(r[0]/r[1]))
for r in rows:
    if max([x or 0 for v in r[6].values() for x in v])>=16: print(r)
