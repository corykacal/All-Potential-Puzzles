import random, sys, collections
from half_turn_flips import *
def rboard(rng, allowed):
    H = rng.choice([2,3,4]); nb = rng.choice([1,2,3]); nw = rng.choice([1,2,2,3]); free=[]; ring=[]
    full=(1<<H)-1
    for i in range(nw):
        n = rng.choice([2,3,4]) if nw<3 else rng.choice([2,3]); r = n>2 and rng.random()<.5
        while True:
            row=[tuple(rng.choice([full,full,rng.randrange(1,full+1)]) for _ in range(nb)) for _ in range(n)]
            b=Board(H,[row],[r])
            if all(k in allowed for k in grade(b)[0]): break
        free.append(row); ring.append(r)
    return Board(H,free,ring)
rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2])
st=collections.Counter()
for allowed in (('same',),('same','turn'),('same','turn','two')):
    for it in range(N):
        b=rboard(rng,allowed); h=b.half()
        pos=tuple(rng.randrange(len(f)) for f in b.free)
        starts=[x for x in itertools.product(range(b.heights),repeat=b.bars) if b.fits(pos,x)]
        if not starts: continue
        hs=b.fall(pos,rng.choice(starts),1)
        for lag in (False,True):
            D=b.distances((pos,hs,1),lag); dbl=lambda p: tuple(2*x for x in p)
            E=h.distances((dbl(pos),hs,1),lag)
            E2={(tuple(x//2 for x in p),q,g):d for (p,q,g),d in E.items() if all(x%2==0 for x in p)}
            assert set(D)<=set(E2) and all(E2[s]<=D[s] for s in D)
            if allowed==('same',): assert D==E2,(b.free,pos,hs)
            elif allowed==('same','turn'):
                assert set(D)==set(E2),(b.free,b.ring,pos,hs,lag)
                m=len(b.free)
                for s in D:
                    assert D[s]<=E2[s]+m*((E2[s]+1)//2)
                    st['turn worst ratio']=max(st['turn worst ratio'],D[s]/max(1,E2[s]))
                    st['turn gain boards',lag]+= 0
                st['turn','gain' if D!=E2 else 'equal',lag]+=1
            else: st['any','more places' if set(D)!=set(E2) else 'gain' if D!=E2 else 'equal',lag]+=1
print(st)
