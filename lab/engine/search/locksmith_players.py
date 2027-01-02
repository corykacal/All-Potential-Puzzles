# Locksmith. Two simulated players, one who reasons by lane. Run: imported by locksmith_check.py
# LOCKSMITH: how long does a player need who can feel the mouths (first and last cell known) but not the inside,
# and who REASONS that each peg answers only to its own lane? Compare with one who treats every key shape as brand new.
import random, heapq, itertools, time
from locksmith_solve import ex
def push(p,c): return 'R' if c=='l' else 'L' if c=='r' else p
def lane_out(p,prof,side,depth):          # depth None = straight through, else turn back in that cell. None = refused at the mouth
    cells=prof if side=='v' else prof[::-1]
    if push(p,cells[0])!=p: return None
    H=len(cells); order=range(H) if depth is None else list(range(depth+1))+list(range(depth-1,-1,-1))
    for i in order: p=push(p,cells[i])
    return p
def play(start,home,slots,mode,rnd,cap=4000):
    K=len(start); H=len(next(iter(slots.values()))[0]); T=list(slots)
    acts=[(t,sd,d) for t in T for sd in 'v^' for d in [None]+list(range(1,H))]; cost=lambda a:1 if a[2] is None else 2
    cand={(t,i):[slots[t][i][0]+''.join(m)+slots[t][i][-1] for m in itertools.product('.lr',repeat=H-2)] for t in T for i in range(K)}
    seen={}; s=start; n=0; tries=0
    while s!=home and n<cap:
        memo={}
        def outs(u,a):
            if mode=='opaque' and (u,a) in seen: return [seen[u,a]]
            if mode=='opaque':
                if any(lane_out(p,slots[a[0]][i],a[1],0) is None for i,p in enumerate(u)): return []
                return None                                     # unknown: could be anything
            r=[]
            for i,p in enumerate(u):
                k=(a,i,p)
                if k not in memo: memo[k]=sorted({x for x in (lane_out(p,c,a[1],a[2]) for c in cand[a[0],i]) if x})
                if not memo[k]: return []
                r.append(memo[k])
            return [''.join(x) for x in itertools.product(*r)]
        dist={s:(0,None)}; pq=[(0,rnd.random(),s,None)]; done=set(); first=None
        while pq:                                                # optimistic shortest plan, random ties
            d,_,u,f=heapq.heappop(pq)
            if u in done: continue
            done.add(u)
            if u==home: first=f; break
            for a in acts:
                o=outs(u,a)
                if o is None: o=[home]
                for v in o:
                    if v not in done and (v not in dist or d+cost(a)<=dist[v][0]):
                        dist[v]=(d+cost(a),None); heapq.heappush(pq,(d+cost(a),rnd.random(),v,f or a))
        if first is None: return None
        t,sd,dep=first; res=''.join(lane_out(p,slots[t][i],sd,dep) for i,p in enumerate(s)); n+=cost(first); tries+=1
        seen[s,first]=res
        for i,p in enumerate(s): cand[t,i]=[c for c in cand[t,i] if lane_out(p,c,sd,dep)==res[i]]
        s=res
    return n,tries
if __name__=='__main__':
    rnd=random.Random(5)
    for name,(st,home,sl) in ex.items():
        for mode,reps in (('lanes',40),('opaque',40)):
            t0=time.time(); r=[]
            while len(r)<reps and time.time()-t0<9: r.append(play(st,home,sl,mode,rnd))
            a=sorted(x[0] for x in r); print(name,mode,"runs",len(r),"strokes mean %.1f  median %d  range %d-%d"%(sum(a)/len(a),a[len(a)//2],a[0],a[-1]))
