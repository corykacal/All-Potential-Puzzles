import itertools,sys,time
from functools import lru_cache
t0=time.time()
def posets(n):
    pr=[(i,j) for i in range(n) for j in range(i+1,n)]
    seen=set()
    for z in range(1<<len(pr)):
        below=[0]*n
        for b,(i,j) in enumerate(pr):
            if z>>b&1: below[j]|=1<<i
        if all((below[i]&~below[j])==0 for j in range(n) for i in range(n) if below[j]>>i&1):
            # cheap invariant dedupe
            yield below
def best(below,h):
    n=len(below);full=(1<<n)-1
    cur={0};r=0
    while full not in cur:
        nx=set()
        for d in cur:
            av=[i for i in range(n) if not d>>i&1 and below[i]&~d==0]
            for c in itertools.combinations(av,min(h,len(av))):
                nx.add(d|sum(1<<i for i in c))
        cur=nx;r+=1
    return r
def one_order(below,T):
    # a linear extension whose consecutive cuts reach T[h] for h=2.. ; dfs over orders
    n=len(below)
    def ext(d,w):
        if len(w)==n: yield w;return
        for i in range(n):
            if not d>>i&1 and below[i]&~d==0: yield from ext(d|1<<i,w+[i])
    for w in ext(0,[]):
        ok=True
        for h,t in T.items():
            k=0;blk=[]
            for x in w:
                if k==0 or len(blk)==h or any(below[x]>>y&1 for y in blk): k+=1;blk=[x]
                else: blk.append(x)
            if k>t: ok=False;break
        if ok: return w
def one_list(below,T):
    n=len(below)
    for w in itertools.permutations(range(n)):
        ok=True
        for h,t in T.items():
            d=0;k=0
            while d!=(1<<n)-1:
                take=[x for x in w if not d>>x&1 and below[x]&~d==0][:h]
                d|=sum(1<<x for x in take);k+=1
            if k>t: ok=False;break
        if ok: return w
for n in range(2,7):
    fa=fb=None;c=0
    for b in posets(n):
        c+=1
        T={h:best(b,h) for h in range(2,n+1)}
        if not fa and one_order(b,T) is None: fa=(b,T)
        if not fb and n<7 and (n<6 or time.time()-t0<40) and one_list(b,T) is None: fb=(b,T)
        if fa and fb: break
        if time.time()-t0>50: break
    sh=lambda q: q and ([(i,j) for j in range(n) for i in range(n) if q[0][j]>>i&1],q[1])
    print(n,c,'order',sh(fa),'list',sh(fb),round(time.time()-t0,1),flush=True)
