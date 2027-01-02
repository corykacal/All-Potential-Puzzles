import sys
sys.path.insert(0,'/home/user/swarm/curvature_rule/lab')
sys.dont_write_bytecode=True
import curvature_rule as cr, test_curvature_rule as t
from collections import Counter
codes=[int(x) for x in open('mixed5.txt')]
stat=Counter()
for c in codes:
    R=[v for v in range(32) if c>>v&1]
    X=t.rule_complex(5,R); b=X.betti()
    words=cr.loop_words(5,R)
    # are walls flat
    info=[]
    for i in range(5):
        for h,w in enumerate(cr.walls(5,R,i)):
            low={v&~(1<<i) for v in w}
            phi={min(low):()}; todo=[min(low)]; flat=True
            while todo:
                v=todo.pop()
                for u in cr.steps(5,low)(v):
                    g=cr.reduce(phi[v]+words[v,u]) if words else None
                    if u not in phi: phi[u]=g; todo.append(u)
                    elif phi[u]!=g: flat=False
            info.append((i,h,len(low),flat))
    mw=t.mixed_walls(5,R)
    stat[len(R),b[1],words is None,all(x[3] for x in info),len(mw)]+=1
for k,v in sorted(stat.items()): print('settings %d loops %d notfree %s allflat %s mixedpairs %d : %d'%(*k,v))
