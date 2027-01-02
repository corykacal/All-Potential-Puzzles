# Talon. Searches ring teeth for a number of claws. Run: python talon_search.py 5 5  (claws, seconds)
# TALON: one ring, K claws. Claw i has one 'let go' tooth at boundary o and one 'grab' tooth at boundary g (N per turn).
import random, sys, itertools, time
N=12
def step(x,s,d,rings):
    h = x if d>0 else (x-1)%N
    x2=(x+d)%N
    for i,(o,g) in enumerate(rings):
        if h==o: s|=1<<i
        elif h==g: s&=~(1<<i)
    return x2,s
def turnbacks(rings,x0=0,s0=0,limit=12):
    W=(1<<len(rings))-1
    seen={}
    layer=[]
    for d in(1,-1):
        x,s=x0,s0
        while (x,s,d) not in seen:
            seen[(x,s,d)]=0; layer.append((x,s,d))
            if s==W: return 0
            x,s=step(x,s,d,rings)
    for lev in range(1,limit):
        nxt=[]
        for (x,s,d) in layer:
            d=-d
            while (x,s,d) not in seen:
                seen[(x,s,d)]=lev; nxt.append((x,s,d))
                if s==W: return lev
                x,s=step(x,s,d,rings)
        layer=nxt
        if not layer: return None
    return None
def rnd(K):
    r=[]
    for i in range(K):
        o=random.randrange(N); g=(o+random.randrange(1,N))%N
        r.append((o,g))
    return r
if __name__=='__main__':
    random.seed(4); K=int(sys.argv[1]); T=time.time(); hist={}; n=0; best=[]
    while time.time()-T<float(sys.argv[2]):
        r=rnd(K); t=turnbacks(r); hist[t]=hist.get(t,0)+1; n+=1
        if t is not None and t==K-2 and len(best)<400: best.append(r)
    print('K',K,'random ring sets',n,'turn-back histogram',{k:round(v/n,4) for k,v in sorted(hist.items(),key=lambda z:(z[0] is None,z[0]))},'kept',len(best))
    # every claw matters: remove each claw
    def sub(r): return [turnbacks(r[:i]+r[i+1:]) for i in range(K)]
    sc=sorted(best,key=lambda r:(max(sub(r)),sum(sub(r))))
    for r in sc[:3]:
        print(r,'drop one claw ->',sub(r))
        # count winning swing plans with exactly K-2 turn-backs, each swing 1..N clicks
        W=(1<<K)-1; tot=win=0
        from functools import lru_cache
        def count(x,s,d,k):
            # number of (n1..nk) plans with all swings 1..N; win if all out at the moment the last swing stops
            global_w=0
            x1,s1=x,s
            for c in range(N):
                x1,s1=step(x1,s1,d,r)
                if k==1: global_w+= (s1==W)
                else: global_w+=count(x1,s1,-d,k-1)
            return global_w
        k=K-1
        if K<=5:
            w=count(0,0,1,k)+count(0,0,-1,k); print('  plans with',k,'swings:',2*N**k,'winning:',w,'= 1 in',round(2*N**k/max(w,1)))
