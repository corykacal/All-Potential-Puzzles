import random, sys, collections
from half_turn_flips import *
rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); st=collections.Counter(); ex={}
for it in range(N):
    H=rng.choice([2,3,4,5]); nb=rng.choice([1,2,3]); n=rng.choice([2,3,4]); full=(1<<H)-1
    row=[tuple(rng.randrange(1,full+1) for _ in range(nb)) for _ in range(n)]
    gp=(0,1); k=kind(row[0],row[1],H); size=rng.choice([3,4,5])
    if not witness(H,row,gp,size): st[k]+=1; continue
    for lag in (False,True):
        b,s,goal,eh,ew=witness(H,row,gp,size,lag)
        assert b.fits(s[0],s[1]) and b.fall(*s)==s[1]
        assert all(z=='same' for r in grade(b)[1:] for z in r), grade(b)
        dw=b.distances(s,lag,lambda s:s[0][-1]==goal)
        hb=b.half(); s2=(tuple(2*p for p in s[0]),)+s[1:]
        dh=hb.distances(s2,lag,lambda s:s[0][-1]==2*goal)
        st[k,lag,dh==eh,dw==ew,(dh or 99)<(dw or 99)]+=1
        if (dh is None or dw is None or dh>=dw or dh!=eh or dw!=ew): print(k,lag,H,row,size,dh,dw,eh,ew)
print(st)
