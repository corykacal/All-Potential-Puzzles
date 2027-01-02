"""Direct machine for an arbitrary finite puzzle: plates, blockers, three-way rods on three different plates, one latch."""
import random,sys,time
from itertools import combinations,product
from core import *
def build(N,moves):
    """labels 0..N-1, N>=3. moves: set of (u,v), u!=v. returns names, blockers, rods, latch, button"""
    P=[]; 
    def new(x): P.append(x); return len(P)-1
    L=[new(('L',u)) for u in range(N)]; R=[new(('R',u)) for u in range(N)]
    l=new('latch'); b=new('button')
    blk=[];rod=[];neg={}
    def no(x):
        if x not in neg:
            neg[x]=new(('not',P[x])); blk.append((x,neg[x]))
        return neg[x]
    for u in range(N):
        for v in range(N):
            if u!=v and (u,v) not in moves: blk.append((L[u],R[v]))
    for u,v in combinations(range(N),2):
        rod.append((no(L[u]),no(L[v]),l)); rod.append((no(R[u]),no(R[v]),no(l)))
    for v in range(N): rod.append((no(b),no(R[v]),L[v]))
    for X in (L,R):
        if N==3: rod.append(tuple(X)); continue
        c=new(('chain',0)); rod.append((X[0],X[1],c))
        for i in range(2,N-2):
            d=new(('chain',i)); rod.append((no(c),X[i],d)); c=d
        rod.append((no(c),X[N-2],X[N-1]))
    assert all(len(set(r))==3 for r in rod) and all(len(set(r))==2 for r in blk)
    return P,blk,rod,l,b,L,R
def states_of(n,blk,rod):
    """depth first search over partial settings"""
    byb=[[] for _ in range(n)]; byr=[[] for _ in range(n)]
    for a,b in blk: byb[max(a,b)].append(min(a,b))
    for r in rod: r=sorted(r); byr[r[2]].append((r[0],r[1]))
    out=[]
    def go(i,s):
        if i==n: out.append(s); return
        for v in (0,1):
            if v:
                if any(s>>a&1 for a in byb[i]): continue
            elif any(not(s>>a&1) and not(s>>c&1) for a,c in byr[i]): continue
            go(i+1,s|v<<i)
    go(0,0); return out
def test(N,moves,names=None):
    P,blk,rod,l,b,L,R=build(N,moves); n=len(P)
    S=states_of(n,blk,rod)
    def read(s):
        row=R if s>>l&1 else L
        on=[u for u in range(N) if s>>row[u]&1]; assert len(on)==1
        return on[0] if names is None else names[on[0]]
    rd={s:read(s) for s in S}
    pos=sorted(set(names)) if names else list(range(N))
    Z={p:set() for p in pos}
    for u,v in moves:
        if names is None: Z[u].add(v)
        elif names[u]!=names[v]: Z[names[u]].add(names[v])
    return n,len(blk),len(rod),len(S),reach_table(S,latch_step(S,l,b,n),rd,Z,None,pos)
if __name__=='__main__':
    t=time.time()
    pr=[(u,v) for u in range(3) for v in range(3) if u!=v]; c=0; mx=0
    for m in range(64):
        mv={pr[i] for i in range(6) if m>>i&1}
        r=test(3,mv); assert r[4][0],(mv,r); c+=1; mx=max(mx,r[3])
    print('all',c,'puzzles on 3 labelled positions; pieces',r[0],'states at most',mx,round(time.time()-t,1),'s')
    # one and two positions: two labels may show the same position; labels of one position are joined both ways
    for names,mvs in [((0,0,0),[()]),((0,1,1),[(),((0,1),),((1,0),),((0,1),(1,0))])]:
        for mv in mvs:
            M={(u,v) for u in range(3) for v in range(3) if u!=v and (names[u]==names[v] or (names[u],names[v]) in mv)}
            r=test(3,M,names); assert r[4][0],(names,mv,r)
    print('one and two positions ok')
    random.seed(2); pr=[(u,v) for u in range(4) for v in range(4) if u!=v]
    t=time.time(); c=0
    while time.time()-t<100:
        mv={x for x in pr if random.random()<random.choice((.15,.3,.5))}
        r=test(4,mv); assert r[4][0],(mv,r); c+=1
    print('random puzzles on 4 positions ok',c,r[:4])
