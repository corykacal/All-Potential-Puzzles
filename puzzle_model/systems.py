"""Finite mechanisms. Unit-cost breadth-first search with checkable certificates.
Only standard library required. Run this file to re-create experiments.json.
"""
from itertools import product
from collections import deque,Counter
from pathlib import Path
import json

def certify(start,step,goal):
    # Exhaust all reachable states. Labels are lower-bound potentials from start.
    dist={start:0}; prev={}; queue=deque([start])
    while queue:
        s=queue.popleft()
        for action,v in step(s):
            if v not in dist:
                dist[v]=dist[s]+1; prev[v]=(s,action); queue.append(v)
    end=min((v for v in dist if goal(v)),key=dist.get,default=None)
    path=[]; at=end
    while at is not None and at!=start:
        s,a=prev[at]
        path.append((a,at)); at=s
    path.reverse()
    check(start,step,goal,dist,path,end is not None)
    return dict(minimum=None if end is None else len(path),start=start,
                actions=path,reachable=len(dist),potential=list(dist.items()))

def check(start,step,goal,dist,path,success):
    # Can be verified without trusting BFS. Finite domain is closed under all moves.
    assert dist[start]==0
    for s,d in dist.items():
        assert not goal(s) or (success and d>=len(path))
        for _,v in step(s):
            assert v in dist and dist[v]<=d+1
    v=start
    for act,w in path:
        assert (act,w) in list(step(v))
        v=w
    assert goal(v)==success

def switches(n):
    """Numbered from the right. Flip i if only bit i-1 is set below it."""
    def step(mask):
        for i in range(n):
            if i==0 or mask% (1<<i)==1<<(i-1):
                yield 'flip '+str(i),mask^(1<<i)
    return step

def sliders(bars,width,height):
    """Each unit-thick bar is defined by (axis,fixed coordinate,length).
    The state holds the first occupied coordinate along each sliding axis.
    """
    def valid(state):
        board=set()
        for t,(axis,fixed,size) in zip(state,bars):
            for k in range(t,t+size):
                x,y=(k,fixed) if axis=='x' else (fixed,k)
                if not(0<=x<width and 0<=y<height) or (x,y) in board: return False
                board.add((x,y))
        return True
    def step(state):
        assert valid(state)
        for i in range(len(bars)):
            for shift in (1,-1):
                b=state[:i]+(state[i]+shift,)+state[i+1:]
                if valid(b): yield chr(65+i)+('+' if shift>0 else '-'),b
    return step

def dial(n):
    def step(x):
        yield 'CW',(x+1)%n
        yield 'CCW',(x-1)%n
    return step

def sync(A,B):
    """Both mechanisms must accept the very same control."""
    def step(pair):
        for a,x in A(pair[0]):
            for b,y in B(pair[1]):
                if a==b: yield a,(x,y)
    return step

def follower(edges):
    """Pin constrained to reversible channels between neighboring detents."""
    def step(u):
        for a,b in edges:
            if u==a: yield 'channel '+str(a)+' to '+str(b),b
            if u==b: yield 'channel '+str(b)+' to '+str(a),a
    return step

def guarded(gates,pads):
    """Gate codes 0..3 require, in order, low=0, low=1, high=0, high=1.
    Pad mask bit i licenses flipping bit i when the ring rule also allows it.
    """
    ring_rule=switches(2)
    def step(s):
        u,x=s
        if u<len(gates):
            for action,y in ring_rule(x):
                if (x^y)&pads[u]: yield action,(u,y)
        for v in (u-1,u+1):
            if 0<=v<=len(gates):
                g=gates[min(u,v)]
                if ((x>>(g//2))&1)==g%2:
                    yield ('out' if v>u else 'back'),(v,x)
    return step

def hybrids():
    # Optimize over all 4^5 requirements and 4^4 interior pad masks.
    # Station zero allows both switches, the exit has no switches.
    hist=Counter(); best=None
    for g in product(range(4),repeat=5):
        for inside in product(range(4),repeat=4):
            pads=(3,)+inside
            step=guarded(g,pads)
            queue=[(0,0)]; d={queue[0]:0}
            for u,x in queue:
                if u==5: break
                for _,s in step((u,x)):
                    if s not in d:
                        d[s]=d[u,x]+1;queue.append(s)
            if u!=5:
                hist['blocked']+=1; continue
            n=d[u,x]; hist[str(n)]+=1
            if not best or n>best[0]: best=(n,g,pads)
    n,g,pads=best
    cert=certify((0,0),guarded(g,pads),lambda z:z[0]==5)
    assert cert['minimum']==n
    return dict(variants=sum(hist.values()),histogram=dict(hist),gates=g,pads=pads,certificate=cert)

def main():
    xy=sync(dial(4),dial(6))
    bars=[('x',1,2),('y',2,2),('x',2,2)]
    track=[(0,1),(1,2),(0,4),(4,5),(5,6),(6,2),(2,3),(3,7),(7,11),(5,9),(9,10)]
    out=dict(track_edges=track,track=certify(10,follower(track),lambda u:u==11),
        guarded_bits=certify(15,switches(4),lambda v:v==0),
        slider_bars=bars,sliders=certify((0,0,2),sliders(bars,4,4),lambda s:s[0]==2),
        sync_reachable=certify((0,0),xy,lambda s:s==(1,5)),
        sync_impossible=certify((0,0),xy,lambda s:s==(1,2)),
        hybrid=hybrids())
    for key,r in out.items():
        if isinstance(r,dict): print(key,{k:v for k,v in r.items() if k!='potential'})
    assert out['guarded_bits']['minimum']==10 and out['sliders']['minimum']==6
    assert out['sync_impossible']['minimum'] is None and out['sync_reachable']['minimum']==5
    Path('experiments.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__': main()
