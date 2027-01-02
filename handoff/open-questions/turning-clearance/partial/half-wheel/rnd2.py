import random, sys, collections
from half_turn_flips import *
rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); st=collections.Counter()
def row(rng,H,nb,n,need):
    full=(1<<H)-1
    while True:
        r=[tuple(rng.choice([full,rng.randrange(1,full+1)]) for _ in range(nb)) for _ in range(n)]
        g=grade(Board(H,[r],[False]))[0]
        if 'two' not in g and (not need or 'turn' in g): return r
for it in range(N):
    H=rng.choice([3,4]); nb=rng.choice([1,2,2,3]); nw=rng.choice([2,3,3])
    free=[row(rng,H,nb,rng.choice([2,3]),i<nw-1 or rng.random()<.3) for i in range(nw)]
    b=Board(H,free,[False]*nw); h=b.half()
    pos=tuple(rng.randrange(len(f)) for f in free)
    S=[x for x in itertools.product(range(H),repeat=nb) if b.fits(pos,x)]
    if not S: continue
    hs=b.fall(pos,rng.choice(S),1)
    for lag in (False,True):
        D=b.distances((pos,hs,1),lag); E=h.distances((tuple(2*x for x in pos),hs,1),lag)
        E2={(tuple(x//2 for x in p),q,g):d for (p,q,g),d in E.items() if all(x%2==0 for x in p)}
        assert set(D)==set(E2)
        for s in D: assert E2[s]<=D[s]<=E2[s]+nw*((E2[s]+1)//2)
        gain=max(D[s]-E2[s] for s in D); st[lag,'gain',gain]+=1
print(st)
# q wheels that all have to change at every flip
for q in (1,2,3):
    for size in (3,4):
        N2=size
        bars=[]; w=[]
        for i in range(q):
            L=[3]*(2*q)+[3]; R=list(L); L[2*i]=2; R[2*i+1]=1   # bar a held up at 1 by the left click, bar b held down at 0 by the right click
            w.append([tuple(L),tuple(R)])
        r=[tuple([3]*(2*q+1))]
        for k in range(size): r+=[tuple([2,1]*q)+(1<<k%2,), tuple([3]*(2*q+1))]
        b=Board(2,w+[r],[False]*(q+1)); s=((0,)*(q+1),(1,0)*q+(0,),-1)
        assert b.fall(*s)==s[1]
        dw=b.distances(s,False,lambda s:s[0][-1]==2*size); dh=b.half().distances(s,False,lambda s:s[0][-1]==4*size)
        print('q',q,'size',size,'half',dh,'=',2*size-1+q,'whole',dw,'=',size+(size-1)*(1+q))
