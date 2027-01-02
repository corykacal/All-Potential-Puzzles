# full chains in at most S subsets of [d]; and linear extensions of posets with at most S ideals
import itertools,time,random,math
Fib=[0,1,1,2,3,5,8,13,21,34]
from fractions import Fraction as Q
def CP(d,h):
    if 2*h<=d: return 2**h,2**h
    l,r=divmod(4*d-3*h,5); j,r2=divmod(2*h-d,5); assert r==r2
    if l>=1: v=2**(l-1)*6**j*Fib[r+3]; return v,v
    c=[Q(1),Q(8,6),Q(14,6),Q(4),Q(6)][r]*6**j; p=[Q(1),Q(8,6),Q(14,6),Q(22,6),Q(6)][r]*6**j
    return int(c),int(p)
# posets: naturally labelled, add max element over an ideal; state= ideal list
t=time.time()
def canon(d): pass
cur={(): None}
# dedupe by sorted ideal family under a cheap invariant is risky, keep labelled but bound the ideals
posets=[frozenset([0])]
for d in range(1,9):
    S=d+1+10; new=set()
    for I in posets:
        for base in I:
            J=set(I)|{i|(1<<(d-1)) for i in I if base&~i==0}
            if len(J)<=S: new.add(frozenset(J))
    posets=new; best={}
    for I in posets:
        P={0:1}
        for s in sorted(I,key=lambda s:bin(s).count('1')):
            if s: P[s]=sum(P[s^(1<<i)] for i in range(d) if s>>i&1 and s^(1<<i) in I)
        n=P[(1<<d)-1]
        for h in range(len(I)-d-1,4*d//3+1): best[h]=max(best.get(h,0),n)
    print('posets',d,len(posets),'mismatch',[(h,best[h],CP(d,h)[1]) for h in best if best[h]!=CP(d,h)[1]],round(time.time()-t),flush=True)
    if time.time()-t>60 or len(posets)>400000:break
# local search on families
def chains(F,d):
    P={0:1}
    for s in F[1:]:
        P[s]=sum(P.get(s^(1<<i),0) for i in range(d) if s>>i&1)
    return P[(1<<d)-1]
random.seed(1)
for d in range(3,10):
    out=[]
    for h in range(d//2+1,4*d//3+1):
        S=d+1+h; target=CP(d,h)[0]; best=0; t0=time.time()
        while time.time()-t0<3:
            full=(1<<d)-1; F={0}
            s=0
            for i in range(d): s|=1<<i; F.add(s)
            while len(F)<S: 
                f=random.choice(list(F)); g=f^(1<<random.randrange(d)); F.add(g)
            val=chains(sorted(F,key=lambda s:bin(s).count('1')),d); T=.6
            for it in range(1500):
                T*=.997
                G=set(F); x=random.choice(list(G-{0,full})); G.discard(x)
                while len(G)<S:
                    f=random.choice(list(G)); g=f^(1<<random.randrange(d)); G.add(g)
                v=chains(sorted(G,key=lambda s:bin(s).count('1')),d)
                if v>0 and (v>=val or random.random()<math.exp((math.log(v)-math.log(val or 1))/max(T,.01))): F,val=G,v
                best=max(best,v)
            if best>target: break
        out.append((h,best,target,'EXCEEDS' if best>target else ''))
    print('families',d,out,flush=True)
