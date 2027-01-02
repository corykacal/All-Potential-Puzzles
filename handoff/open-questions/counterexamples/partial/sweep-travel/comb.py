from functools import lru_cache
from itertools import product, combinations
# feedback identification capacity by brute force with raw replies; the comb is a list of offsets
def caps(off,T,N):
    span=off[-1]
    @lru_cache(None)
    def f(lo,hi):   # candidates lo..hi-1 ; least worst presses to identify
        if hi-lo<=1: return 0
        best=99
        for s in range(lo+1-span,hi):
            # thresholds s+o, reply = number of thresholds <= x
            cuts=sorted({s+o for o in off if lo<s+o<hi})
            if not cuts: continue
            pts=[lo]+cuts+[hi]
            w=0
            for a,b in zip(pts,pts[1:]):
                w=max(w,f(a,b))
                if w+1>=best: break
            best=min(best,w+1)
        return best
    out=[]; n=1
    res=[1]*(T+1)
    for n in range(1,N+1):
        v=f(0,n)
        for t in range(v,T+1): res[t]=n
        if v>T: break
    return res
def W(g,c):
    b=s=0
    for x in g:
        s=s+x if x<=c else 0; b=max(b,s)
    return b
def formula(g,T):
    C=[1]
    for t in range(T): C.append(2*C[-1]+W(g,C[-1]))
    return C
n=0
for b in range(1,6):
    for g in product(range(1,8),repeat=b-1):
        if sum(g)>9: continue
        off=[0]
        for x in g: off.append(off[-1]+x)
        C=formula(g,3); R=caps(tuple(off),3,C[3]+2)
        assert R==C,(g,R,C); n+=1
print('combs checked',n)
# best 4 contact combs for 3 presses, all gaps up to 40
best=max((formula(g,3)[3],-sum(g),g) for g in product(range(1,41),repeat=3)); print(best)
print('equal',max(formula((p,)*3,3)[3] for p in range(1,41)))
mn=min(sum(g) for g in product(range(1,41),repeat=3) if formula(g,3)[3]==34); print('least span',mn,sorted({tuple(sorted(g)) for g in product(range(1,12),repeat=3) if formula(g,3)[3]==34}))
# full equality game: total = A + delta
def equality(off,N):
    span=off[-1]
    def one(lo,hi):
        for s in range(lo+1-span,hi):
            cuts=sorted({s+o for o in off if lo<s+o<hi})
            if cuts: yield [lo]+cuts+[hi]
    @lru_cache(None)
    def second(lo,hi,a,b): # y in lo..hi-1 , x in a..b-1 known; verdict constant?
        # constant if intervals disjoint or both equal singletons
        if hi<=a or b<=lo or (hi-lo==1 and b-a==1): return 0
        return 1+min((max(second(p,q,a,b) for p,q in zip(P,P[1:])) for P in one(lo,hi)),default=99)
    @lru_cache(None)
    def first(a,b):
        v=second(0,N,a,b) if b-a==1 else 99
        if b-a>1:
            v=min(v,1+min(max(first(p,q) for p,q in zip(P,P[1:])) for P in one(a,b)))
        return v
    return first(0,N)
k=0
for b in range(1,4):
    for g in product(range(1,5),repeat=b-1):
        off=[0]
        for x in g: off.append(off[-1]+x)
        for N in range(3,13):
            C=formula(g,6); A=next(t for t in range(7) if C[t]>=N); d=1 if 1 in g else 2
            assert equality(tuple(off),N)==A+d,(g,N,equality(tuple(off),N),A,d); k+=1
print('equality games',k)
