import sys
sys.path.insert(0,'lab')
from median_bars import *
# free trees with n vertices by canonical form
def canon(adj):
    def c(v,p): return '('+''.join(sorted(c(w,v) for w in adj[v] if w!=p))+')'
    return min(c(v,None) for v in range(len(adj)))
level={canon(graph([(0,1)])):graph([(0,1)])}
n=2
import time
t=time.time()
while n<13:
    nxt={}
    for adj in level.values():
        for v in range(n):
            if len(adj[v])<4:
                a=[set(x) for x in adj]+[{v}]; a[v].add(n)
                nxt.setdefault(canon(a),a)
    level=nxt;n+=1
    bad=[]
    for a in level.values():
        H=halves(a); L=(sum(len(x)==1 for x in a)+1)//2
        b,_=crossing_bars(H,2,L)
        if len(b)>L: bad.append((len(b),L,a))
    print(n,len(level),len(bad),[(x,y,[(u,v) for u in range(len(a)) for v in a[u] if u<v]) for x,y,a in bad[:2]],time.time()-t,flush=True)
