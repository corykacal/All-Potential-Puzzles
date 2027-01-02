# Locksmith. Which key shapes a solved key can reach. Run: imported by locksmith_check.py
import random
from locksmith_solve import ex, moves, solve
def reach(s,sl):
    R={s};q=[s]
    while q:
        for v in moves(q.pop(),sl):
            if v not in R: R.add(v);q.append(v)
    return R
def dist_all(home,sl,states):
    import heapq
    rev={}
    for a in states:
        for b,(k,_) in moves(a,sl).items(): rev.setdefault(b,[]).append((a,k))
    d={home:0};pq=[(0,home)]
    while pq:
        x,u=heapq.heappop(pq)
        for a,k in rev.get(u,[]):
            if x+k<d.get(a,999): d[a]=x+k;heapq.heappush(pq,(x+k,a))
    return d
if __name__=='__main__':
    for n,(st,home,sl) in ex.items():
        H=reach(home,sl);S=reach(st,sl);d=dist_all(home,sl,S|H)
        print(n,"from home reach",len(H),"| from start reach",len(S),"| start reachable again from home:",st in H,"| strokes home from each shape reachable after a win:",sorted(d[x] for x in H))
