# Roundhouse. Solver for a turntable, three sidings and four sliders. Run: python roundhouse.py
import collections, sys, itertools, random, time
# Turntable with one straight slot, n sidings (odd n: one end faces a siding, the other faces the rim wall).
# A position forgets where cars sit inside the corridor they can freely slide in. A turn = choose a split with no car across the edge, then turn.
def graph(caps,L,cars):
    n=len(caps); ln=dict(zip('abcdefgh',cars)); ln.update({k.upper():v for k,v in list(ln.items())})
    S=lambda s: sum(ln[c] for c in s)
    fl=lambda s: s[::-1].swapcase()
    # state: (faced siding a, corridor from deep end of siding a to far end of table, other sidings tuple deep->centre ... index order)
    def succ(x):
        a,cor,sd=x; o=set()
        for i in range(len(cor)+1):
            sa,tt=cor[:i],cor[i:]
            if S(sa)>caps[a]: break
            if S(tt)>L: continue
            full=list(sd); full[a]=sa
            for na in range(n):
                for r in (0,1):
                    if na==a and not r: continue
                    t=fl(tt) if r else tt
                    rest=list(full); c2=rest[na]+t; rest[na]=None
                    o.add((na,c2,tuple(rest)))
        o.discard(x); return o
    return succ,S
def bfs(succ,s,lim=10**7):
    d={s:0}; q=collections.deque([s])
    while q:
        u=q.popleft()
        for v in succ(u):
            if v not in d:
                d[v]=d[u]+1; q.append(v)
        if len(d)>lim: return None
    return d
if __name__=='__main__':
    t0=time.time()
    for label,caps,L,cars,home in [('A',(3,3,3),2,(1,1,2,2),(0,'db',(None,'','ca'))),('D',(2,2,1),3,(2,1,2,1),(0,'ca',(None,'bd','')))]:
        succ,S=graph(caps,L,cars); d=bfs(succ,home); far=max(d,key=d.get)
        sym=all(u in succ(v) for u in itertools.islice(d,300) for v in succ(u))
        print(label,'positions',len(d),'deepest from this home',d[far],'mean %.1f'%(sum(d.values())/len(d)),'symmetric',sym,'choices/position %.1f'%(sum(len(succ(u)) for u in itertools.islice(d,2000))/min(2000,len(d))),flush=True)
        # best home
        best=(0,None); rng=random.Random(1)
        cand=rng.sample(list(d),min(60,len(d)))
        for h in cand:
            e=bfs(succ,h); m=max(e.values())
            if m>best[0]: best=(m,h,max(e,key=e.get))
            if time.time()-t0>25: break
        print('   deepest over sampled homes',best,flush=True)
        u=far; path=[u]
        while u!=home:
            u=next(v for v in succ(u) if d.get(v,99)==d[u]-1); path.append(u)
        if label=='A':
            for p in path: print('    ',p)
