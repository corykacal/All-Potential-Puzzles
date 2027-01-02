"""Exact solver for one common prescription.  States 0..n-1; a command is a tuple (image or None), or a tuple of
frozensets of outcomes.  r[q] = reading.  req[o] = list of sets of allowed resulting readings (one per visible move)."""
from functools import lru_cache
def outs(x):
    return () if x is None else ((x,) if isinstance(x,int) else tuple(x))
def post(B,c,S,r):
    """None if c is illegal on B for the request S, otherwise {reading: successor belief}."""
    res={}
    for q in B:
        t=outs(c[q])
        if not t: return None
        for p in t:
            if r[p] not in S: return None
            res.setdefault(r[p],set()).add(p)
    return {o:frozenset(b) for o,b in res.items()}
def solve(r,cmds,req,start):
    """Greatest fixed point over reachable (reading,belief). Returns (wins, winning set, rounds, policy)."""
    todo=[start]; opts={}
    while todo:
        B=todo.pop()
        if B in opts: continue
        o=r[next(iter(B))]; opts[B]=[]
        for S in req[o]:
            row=[]
            for i,c in enumerate(cmds):
                p=post(B,c,S,r)
                if p is not None: row.append((i,tuple(p.values()))); todo+=p.values()
            opts[B].append(row)
    W=set(opts); rounds=0; died={}
    while True:
        bad={B for B in W if any(not any(all(x in W for x in s) for _,s in row) for row in opts[B])}
        if not bad: break
        rounds+=1; W-=bad
        for B in bad: died[B]=rounds
    pol={B:[next(i for i,s in row if all(x in W for x in s)) for row in opts[B]] for B in W}
    return start in W,W,died.get(start,0),pol
def fiber_test(r,cmds,req):
    """The local condition: every request at every reading has a command legal on the whole fiber."""
    return all(any(post(F(r,o),c,S,r) is not None for c in cmds) for o in range(len(req)) for S in req[o])
def F(r,o): return frozenset(q for q in range(len(r)) if r[q]==o)
def individually(r,cmds,req,start):
    """Every single hidden state of start wins when known (commands may depend on the state)."""
    return all(solve(r,cmds,req,frozenset([q]))[0] for q in start)
def direct_reset(r,cmds,req,home):
    """Polynomial algorithm for partial injections when every reading reachable in the reference has the request {home}."""
    H=F(r,home); K={H}
    for c in cmds:
        for o in range(len(req)):
            K.add(frozenset(q for q in F(r,o) if c[q] in H))
    K={B for B in K if len(B)==len(H)}; W=set(K)
    def ok(B):
        o=r[next(iter(B))]
        return all(any((p:=post(B,c,S,r)) is not None and all(x in W for x in p.values()) for c in cmds) for S in req[o])
    while True:
        bad={B for B in W if not ok(B)}
        if not bad: return H in W
        W-=bad
