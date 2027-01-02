# Locksmith. Second solver, written from the rules. Run: python locksmith_solve.py
# Independent re-check of the two printed LOCKSMITH examples (written from the rules, not from the C code).
# A peg is 'L' or 'R'. Cell char 'l' = rail on the left (peg must be R), 'r' = rail on the right (peg must be L).
from collections import deque
import heapq
def pushed(shape,cell): return ''.join('R' if c=='l' else 'L' if c=='r' else p for p,c in zip(shape,cell))
def run(shape,cells):
    """all (result, strokes) from one visit to a slot; cells listed in the order met when entering from this side"""
    if pushed(shape,cells[0])!=shape: return []          # square mouth: a wrong peg hits the rail end
    H=len(cells); best={}; seen={(0,shape,1):1}; q=deque([(0,shape,1)])
    # BFS on (cell, shape, heading); a reversal costs one stroke; 0-1 BFS
    while q:
        pos,s,d=q.popleft(); k=seen[(pos,s,d)]
        t=(pos,s,-d)
        if seen.get(t,99)>k+1: seen[t]=k+1; q.append(t)
        n=pos+d
        if n<0 or n>=H:
            best[s]=min(best.get(s,99),k); continue
        t=(n,pushed(s,cells[n]),d)
        if seen.get(t,99)>k: seen[t]=k; q.appendleft(t)
    return list(best.items())
def moves(shape,slots):
    out={}
    for name,lanes in slots.items():
        cells=list(zip(*lanes))
        for side,order in (('v',cells),('^',cells[::-1])):
            for s,k in run(shape,order):
                if s!=shape and k<out.get(s,(99,))[0]: out[s]=(k,name+side+('' if k==1 else '(back)' if k==2 else '(wiggle)'))
    return out
def solve(start,home,slots):
    G={start:moves(start,slots)}; todo=[start]
    while todo:
        for s in G[todo.pop()]:
            if s not in G: G[s]=moves(s,slots); todo.append(s)
    dist={home:0} if home in G else {}
    pq=[(0,home)] if home in G else []
    rev={}
    for a in G:
        for b,(k,_) in G[a].items(): rev.setdefault(b,[]).append((a,k))
    while pq:
        d,u=heapq.heappop(pq)
        if d>dist[u]: continue
        for a,k in rev.get(u,[]):
            if d+k<dist.get(a,1e9): dist[a]=d+k; heapq.heappush(pq,(d+k,a))
    def ways(u):
        if u==home: return 1
        return sum(ways(v) for v,(k,_) in G[u].items() if dist.get(v,1e9)==dist[u]-k)
    def setback(r):
        h=lambda s:sum(a!=b for a,b in zip(s,home)); best={(start,h(start)):0}; pq=[(0,start,h(start))]
        while pq:
            d,u,b=heapq.heappop(pq)
            if u==home: return d
            if d>best[(u,b)]: continue
            for v,(k,_) in G[u].items():
                if h(v)>b+r: continue
                n=(v,min(b,h(v)))
                if d+k<best.get(n,1e9): best[n]=d+k; heapq.heappush(pq,(d+k,)+n)
    path=[]; u=start
    while start in dist and u!=home:
        v,(k,nm)=min(((v,x) for v,x in G[u].items() if dist.get(v,1e9)==dist[u]-x[0])); path.append(nm); u=v
    return dist.get(start), len(G), all(s in dist for s in G), ways(start) if start in dist else 0, [setback(r) for r in range(4)], path
ex={'easy':('RLRR','LLRR',{'A':'..r .r. r.. ...'.split(),'B':'l.. .l. rl. ...'.split()}),
    'hard':('LLRLL','LRRLR',{'A':'..l ... .r. ... r..'.split(),'B':'l.. ..l l.r ... .l.'.split(),'C':'r.. ... .l. ... ..r'.split()})}
for n,(st,home,sl) in ex.items():
    print(n,solve(st,home,sl))
    for k in sl: print('   without',k,solve(st,home,{a:b for a,b in sl.items() if a!=k})[0])
