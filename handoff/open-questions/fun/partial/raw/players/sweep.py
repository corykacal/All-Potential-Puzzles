import sys; sys.path.insert(0,'/tmp/w2/code')
from solvers import *
def med(P, ch, runs=300, cap=2000):
    R=[attempt(P,ch,random.Random(7+i),cap) for i in range(runs)]
    mv=sorted(r['moves'] if r['end']=='solved' else 10**9 for r in R); return mv[runs//2] if mv[runs//2]<10**9 else '>%d'%cap
base=dict(K=3,notice=.9,lapse=.05)
for P in PUZ:
    print(P.name, bfs(P))
    print('  wanderer K', {K: med(P, wanderer(K,.9,.05)) for K in (0,1,2,3,5,7,12)})
    print('  improver K', {K: med(P, improver(K,.9,.05)) for K in (0,1,2,3,5,7,12)})
    print('  improver lapse', {l: med(P, improver(3,.9,l)) for l in (0,.02,.05,.1,.2)})
    print('  planner stop', {l: med(P, planner(stop=l)) for l in (.5,.2,.1,.05,.02)})
    print('  planner depth', {l: med(P, planner(depth=l)) for l in (1,2,3,5,7)})
    print('  planner miss', {l: med(P, planner(miss=l)) for l in (0,.1,.2,.4)})
    print('  planner noise', {l: med(P, planner(noise=l)) for l in (0,.5,1,2)})
