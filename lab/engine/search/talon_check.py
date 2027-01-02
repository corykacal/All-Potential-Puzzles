# Talon. Second solver for the example ring, written in the file. Run: python talon_check.py
# TALON independent check. Ring at click p of 12. Crossing boundary b (between click b-1 and b) in EITHER direction:
# claw i opens if its let-go tooth is on b, closes if its grab tooth is on b. Win = all open.
import heapq, random, itertools
N=12; rings=[(8,2),(0,9),(4,3),(9,10),(3,8)]
def step(p,o,d,R):
    b=(p+1)%N if d>0 else p
    for i,(g,c) in enumerate(R):
        if g==b:o|=1<<i
        if c==b:o&=~(1<<i)
    return (p+d)%N,o
def solve(R):
    full=(1<<len(R))-1
    # state class reachable after wiping memory with one full turn
    p,o=0,0
    for _ in range(N): p,o=step(p,o,1,R)
    S={(p,o)};q=[(p,o)]
    while q:
        u=q.pop()
        for d in(1,-1):
            v=step(*u,d,R)
            if v not in S:S.add(v);q.append(v)
    goal=[s for s in S if s[1]==full]
    if not goal:return None
    def far(costturn,costclick):
        # cost from each (state,heading) back to goal by reverse search
        rev={}
        for u in S:
            for d in(1,-1): rev.setdefault((step(*u,d,R)),[]).append((u,d))
        D={};pq=[]
        for g in goal:
            D[g,0]=0;heapq.heappush(pq,(0,g,0))
        best={g:0 for g in goal}
        # node (state, d_next) = cost to win from state if the next click goes d
        cost={};pq=[]
        for g in goal:
            for u,d in rev.get(g,[]):
                if u[1]!=full: heapq.heappush(pq,(costclick,u,d))
        while pq:
            c,u,d=heapq.heappop(pq)
            if (u,d) in cost or u[1]==full:continue
            cost[u,d]=c
            for w,e in rev.get(u,[]):
                if (w,e) not in cost: heapq.heappush(pq,(c+costclick+(costturn if e!=d else 0),w,e))
        return {u:min(cost.get((u,1),1e9),cost.get((u,-1),1e9)) for u in S if u[1]!=full}
    turns=far(1,0); clicks=far(0,1)
    return dict(states=len(S),max_turnbacks=max(turns.values()),max_clicks=max(clicks.values()),stuck=sum(v>=1e9 for v in turns.values()),solved_positions=len(goal))
print("all five:",solve(rings))
for i in range(5): print("  without claw",i+1,solve(rings[:i]+rings[i+1:]))
# random fiddler
rnd=random.Random(4);tot=[]
for _ in range(300):
    p,o=0,0
    for _ in range(N):p,o=step(p,o,1,rings)
    n=0;d=1
    while o!=31 and n<60000:
        d=-d;n+=1
        for _ in range(rnd.randint(1,12)):
            p,o=step(p,o,d,rings)
            if o==31:break
    tot.append(n)
print("random fiddler: mean %.0f swings"%(sum(tot)/len(tot)))
# how many of all four-swing plans win (first swing = at least a full turn to wipe memory, then three swings of 1-12 clicks)
win=tot4=0
for d0 in(1,-1):
    for a in range(12,24):
        p0,o0=0,0
        for _ in range(a):p0,o0=step(p0,o0,d0,rings)
        for x in range(1,13):
            p1,o1=p0,o0
            for _ in range(x):p1,o1=step(p1,o1,-d0,rings)
            for y in range(1,13):
                p2,o2=p1,o1
                for _ in range(y):p2,o2=step(p2,o2,d0,rings)
                for z in range(1,13):
                    p3,o3=p2,o2;hit=0
                    for _ in range(z):p3,o3=step(p3,o3,-d0,rings)
                    tot4+=1;win+=o3==31
print("four-swing plans that end open: %d of %d"%(win,tot4))
