"""Cross-check against the definition, without beliefs or memo: a policy is a map from request/reading histories to commands;
each hidden start is simulated separately.  Histories up to length T=(number of nonempty same-reading sets) decide the game."""
import itertools,sys,random
from B2_solver import *
def brute(r,cmds,req,start,T):
    # runs: list of current poses of separately simulated plays sharing one visible history
    def go(runs,o,t):
        if t==0: return True
        for S in req[o]:
            good=False
            for c in cmds:
                ends=[]; bad=False
                for q in runs:
                    v=c[q]
                    v=[] if v is None else ([v] if isinstance(v,int) else list(v))
                    if not v or any(r[p] not in S for p in v): bad=True;break
                    ends+=v
                if bad: continue
                if all(go([p for p in ends if r[p]==x],x,t-1) for x in set(r[p] for p in ends)): good=True;break
            if not good: return False
        return True
    return go(sorted(start),r[min(start)],T)
def T(r): return sum(2**r.count(o)-1 for o in set(r))
def dets(k): # request menus: nonempty sets of deterministic targets
    o=[[{x} for x in s] for j in range(1,k+1) for s in itertools.combinations(range(k),j)]
    return list(itertools.product(o,repeat=k))
def inj(c): v=[x for x in c if x is not None]; return len(v)==len(set(v))
def run(n,only_inj,rs,nc):
    C=[c for c in itertools.product([None]+list(range(n)),repeat=n) if not only_inj or inj(c)]
    N=w=mem=lost=0; far=(0,None); dr=0
    for r in rs:
        k=max(r)+1
        for req in dets(k):
            for cs in itertools.combinations(C,nc):
                H=F(r,0); a,W,rd,_=solve(r,cs,req,H); N+=1; w+=a
                assert a==brute(r,cs,req,H,T(r)),(r,cs,req)
                ft=fiber_test(r,cs,req)
                if ft: assert a
                assert ft==all(solve(r,cs,req,F(r,o))[0] for o in range(k))
                mem+= a and not ft
                if k==1: assert a==ft
                strong = k==1 or ({1} in req[0] and {0} in req[1])
                if only_inj and strong and len({r.count(o) for o in range(k)})==1: assert a==ft
                if only_inj and all({0} in m for m in req): dr+=1; assert a==direct_reset(r,cs,req,0)
                if not a and individually(r,cs,req,H):
                    lost+=1
                    if rd>far[0]: far=(rd,(r,cs,req))
    print(f"n={n} inj={only_inj} cmds={nc}: {N} instances, {w} won, {mem} won though fiber test fails, {lost} individually winnable but no common prescription, direct-reset algorithm compared {dr}; latest failure {far}",flush=True)
if __name__=="__main__":
    run(2,False,[(0,0),(0,1)],2)
    run(3,False,[(0,0,0),(0,0,1),(0,1,1)],2)
    run(3,True,[(0,0,0),(0,0,1),(0,1,1)],2)
    run(2,True,[(0,0),(0,1)],3)
    # nondeterministic outcomes and references with several allowed readings
    rnd=random.Random(1); N=w=0
    for _ in range(20000):
        r=rnd.choice([(0,0,0),(0,0,1),(0,1,1),(0,1,2)]); k=max(r)+1
        cs=[tuple(frozenset(q for q in range(3) if rnd.random()<.4) for _ in range(3)) for _ in range(2)]
        req=[[set(rnd.sample(range(k),rnd.randint(1,k))) for _ in range(rnd.randint(1,2))] for _ in range(k)]
        a=solve(r,cs,req,F(r,0))[0]; N+=1; w+=a; assert a==brute(r,cs,req,F(r,0),T(r))
    print("nondeterministic random sample",N,"won",w)
