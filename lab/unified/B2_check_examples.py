import itertools,random
from B2_solver import *
from B2_check_small import dets
# Second Press: pockets 0,1 show green; 2,3 show blue.  X: 3->0 only.  Y: 0->2, 1->3, 2->0, jams at 3.
r=(0,0,1,1); X=(None,None,None,0); Y=(2,3,0,None); req=[[{1}],[{0}]]
a,_,rd,_=solve(r,(X,Y),req,F(r,0)); assert not a and rd==2 and individually(r,(X,Y),req,F(r,0)); print("Second Press: no common plan, fails at press",rd)
# no belief on at most three pockets has a delayed failure (two commands, all partial functions, deterministic menus)
for rr in [(0,0,0),(0,0,1),(0,1,1)]:
    for cs in itertools.combinations(itertools.product((None,0,1,2),repeat=3),2):
        for rq in dets(max(rr)+1):
            a,_,rd,_=solve(rr,cs,rq,F(rr,0))
            assert a or rd==1 or not individually(rr,cs,rq,F(rr,0))
print("no delayed failure with three states and two commands")
# Cups: knob i jams exactly at cup i
for k in range(2,8):
    C=[tuple(None if q==i else q for q in range(k)) for i in range(k)]; rr=(0,)*k
    for s in range(1,k+1):
        for B in itertools.combinations(range(k),s): assert solve(rr,C,[[{0}]],frozenset(B))[0]==(s<k)
print("Cups: every proper subset wins, the whole fiber loses, k=2..7")
# memory needed: 0 green; 1,2 blue.  c:0->1,1->2  d:2->1.  Green asks blue, blue asks blue.
c=(1,2,None); d=(None,None,1); rr=(0,1,1); rq=[[{1}],[{1}]]
assert solve(rr,(c,d),rq,F(rr,0))[0] and not fiber_test(rr,(c,d),rq); print("history-dependent win without a fiber rule")
# NP-hardness reduction on one cycle of requests with partial injections
def sat3(n,cl):
    L=n+len(cl)+n; Q=[(0,(i,0)) for i in range(n)]+[(s,(i,b)) for s in range(1,L) for i in range(n) for b in (0,1)]; ix={q:j for j,q in enumerate(Q)}; C=[]
    def add(s,g): C.append(tuple(ix.get(((s+1)%L,y)) if o==s and (y:=g(t)) is not None else None for o,t in Q))
    for i in range(n):
        add(i,lambda t:t); add(i,lambda t:(i,1) if t==(i,0) else (None if t[0]==i else t))
        for b in (0,1): add(n+len(cl)+i,lambda t:(None if t[1]!=b else (i,0)) if t[0]==i else t)
    for j,c in enumerate(cl):
        for i,b in c: add(n+j,lambda t:None if t==(i,1-b) else t)
    for c in C: v=[x for x in c if x is not None]; assert len(v)==len(set(v))
    return tuple(q[0] for q in Q),C,[[{(s+1)%L}] for s in range(L)]
rnd=random.Random(5); cnt=[0,0]
for _ in range(300):
    n=3; cl=[[(rnd.randrange(n),rnd.randrange(2)) for _ in range(rnd.choice((1,2,3)))] for _ in range(rnd.randint(1,8))]
    s=any(all(any(x[i]==b for i,b in c) for c in cl) for x in itertools.product((0,1),repeat=n))
    R,C,rq=sat3(n,cl); assert solve(R,C,rq,F(R,0))[0]==s; cnt[s]+=1
print("3SAT reduction: unsatisfiable, satisfiable",cnt)
