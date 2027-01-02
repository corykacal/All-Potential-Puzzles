# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# one rod, four places, rule with three choices; exact amortized cost
from itertools import product
from collections import deque
PL=[(0,0),(1,0),(0,1),(1,1)]
use=lambda w:2 if w[1] else (1 if w[0] else 0)
hop=lambda w:[(1-w[0],w[1]),(w[0],1-w[1])]
pat={'all different':[0,1,2],'0=2':[0,1,0],'1=2':[0,1,1],'0=1':[0,0,1],'all equal':[0,0,0]}
def phi(name,S,w):
    f=''.join(str(int(i in S)) for i in range(3)); k=PL.index(w)
    T={'all different':{'100':[0,9,9,9],'010':[9,0,9,9],'001':[9,9,2,2],'110':[1,1,9,9],'101':[3,9,1,5],'011':[9,3,5,1],'111':[4,4,2,2]},
       '0=2':{'101':[0,9,2,0],'010':[9,0,9,9],'111':[1,1,5,1]},
       '1=2':{'011':[9,0,0,2],'100':[0,9,9,9],'111':[1,1,1,5]},
       '0=1':{'110':[0,0,9,9],'001':[9,9,0,0],'111':[1,1,1,1]},
       'all equal':{'111':[0,0,0,0]}}
    return T[name][f][k]
for name,p in pat.items():
    m=max(p)+1; worst=-99; top=0
    for on in product([0,1],repeat=m):
        S={k for k in range(3) if on[p[k]]}
        if not S: continue
        for w in PL:
            if use(w) not in S: continue
            top=max(top,phi(name,S,w))
            for i in range(m):
                on2=list(on); on2[i]^=1
                S2={k for k in range(3) if on2[p[k]]}
                if not S2: continue
                best=99
                for path in [[w]]+[[w,u] for u in hop(w)]+[[w,u,v] for u in hop(w) for v in hop(u) if v!=w]:
                    if all(use(q) in S for q in path) and use(path[-1]) in S2:
                        best=min(best,4*(len(path)-1)+phi(name,S2,path[-1])-phi(name,S,w))
                worst=max(worst,best)
    print(name,'largest step',worst,'largest potential',top)
# exact lower bound along the cycle
seq=[2,2,1,0,2,2,0,1]
on=[0,1,1]; cost={(0,1):0}
def close(cost,S):
    cost={w:c for w,c in cost.items()}
    for _ in range(4):
        for w in list(cost):
            for u in hop(w):
                if use(u) in S and cost[w]+1<cost.get(u,99): cost[u]=cost[w]+1
    return cost
for t in range(17):
    S={k for k in range(3) if on[k]}
    cost=close(cost,S)
    print(t,on,[cost.get(w,'-') for w in PL],'min',min(cost.values()))
    i=seq[t%8]; on[i]^=1
    S2={k for k in range(3) if on[k]}
    cost={w:c for w,c in cost.items() if use(w) in S2}
