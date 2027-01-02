import itertools,sys,time
from puzzle_layers import loop_lengths
for p in (3,4,5,6,7):
    best={}
    t=time.time()
    for s in itertools.product((1,-1),repeat=p):
        if s[0]!=1: continue
        a=tuple((i+s[i])%p for i in range(p)); b=tuple((i-s[i])%p for i in range(p))
        L=loop_lengths([a,b],limit=60000)
        key=None if L is None else tuple(sorted(L))
        best.setdefault(key,s)
        if time.time()-t>150: break
    print(p,best,flush=True)
