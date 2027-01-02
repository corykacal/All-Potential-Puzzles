"""Helper trick: replace 'not a' by a helper a2 that is blocked against a. Direct test of the full definition."""
import random,sys
from core import *
def translate(n,rules,drop=True):
    """pieces 0..n-1 as before, helper of i is n+i. Only positive rods and blockers."""
    out=[((i,0),(n+i,0)) for i in range(n)]
    for c in rules:
        if drop and any((i,1-b) in c for i,b in c): continue
        out.append(tuple((i,1) if b else (n+i,1) for i,b in c))
    return out
def check(n,rules,law,readf,drop=True):
    base=legal_states(n,rules)
    if not base: return None
    big=legal_states(2*n,translate(n,rules,drop))
    m=(1<<n)-1
    def allow(s,t):
        if law is None: return True
        l,b=law
        return not ((s>>l&1) and not (t>>l&1) and not (s>>b&1))
    SB=set(base); SG=set(big)
    bstep=lambda s:[s^(1<<i) for i in range(n) if s^(1<<i) in SB and allow(s,s^(1<<i))]
    gstep=lambda s:[s^(1<<i) for i in range(2*n) if s^(1<<i) in SG and allow(s,s^(1<<i))]
    # finest reading: the base state itself, puzzle = base graph
    Z={s:tuple(bstep(s)) for s in base}
    if not big: return False,'empty'
    ok=reach_table(big,gstep,{s:s&m for s in big},Z,None,base)
    return ok
random.seed(1)
lits=lambda n:[(i,b) for i in range(n) for b in (0,1)]
cnt=0
# all single rules with up to three literals on up to 3 pieces, repeats allowed, no latch and latch
from itertools import combinations_with_replacement as cwr
bad=[]
for n in (1,2,3):
    for w in (1,2,3):
        for c in cwr(lits(n),w):
            taut=any((i,1-b) in c for i,b in c)
            for law in [None]+[(l,b) for l in range(n) for b in range(n) if l!=b]:
                r=check(n,[c],law,None); cnt+=1
                assert r is None or r[0],(n,c,law,r)
                r2=check(n,[c],law,None,drop=False)
                if r2 is not None and not r2[0]: bad.append((n,c,law)); assert taut
                elif taut: pass
print('single rules ok',cnt,'; without dropping always-true rules the translation fails on',len(bad),'first',bad[0])
# all pairs of 3-literal rules on 3 pieces, all pairs of rules n=3
L3=[c for w in (2,3) for c in cwr(lits(3),w)]
k=0
for a,c in combinations(L3,2):
    r=check(3,[a,c],None,None); assert r is None or r[0]; k+=1
print('pairs of rules on 3 pieces ok',k)
k=e=0
for _ in range(1500):
    n=random.choice((3,4,5)); m=random.randint(1,3*n)
    R=[tuple(random.choice(lits(n)) for _ in range(random.choice((2,3,3)))) for _ in range(m)]
    law=random.choice([None,tuple(random.sample(range(n),2))])
    r=check(n,R,law,None)
    if r is None: e+=1; continue
    assert r[0],(n,R,law,r); k+=1
print('random rule lists ok',k,'(no legal state:',e,')')
