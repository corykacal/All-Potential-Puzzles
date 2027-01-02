import sys,random,time
sys.path.insert(0,'/home/user/swarm/bar_groups/lab')
from bar_groups import *
cx=Complex(*bars_to_squares(*GENUS_TWO))
cross=cx.crossings()
deg={w:sum(1 for e in cross if w in e) for w in cx.walls}
print('deg',deg, 'crossings',len(cross))
# number of distinct poses as walls are merged: local search by merging two families with best gain
def score(f):
    maps=[cx.regions(x) for x in f]
    return len({tuple(m[v] for m in maps) for v in cx.corners})
def okmerge(f,g):
    return all(frozenset((a,b)) not in cross for a in f for b in g)
rng=random.Random(2)
t=time.time()
best=0
while time.time()-t<40:
    f=[frozenset([w]) for w in cx.walls]
    while True:
        pairs=[(i,j) for i in range(len(f)) for j in range(i) if okmerge(f[i],f[j]) and cx._simple(f[i]|f[j])]
        if not pairs: break
        rng.shuffle(pairs)
        cur=None
        for i,j in pairs[:12]:
            g=[x for k,x in enumerate(f) if k not in(i,j)]+[f[i]|f[j]]
            s=score(g)
            if cur is None or s>cur[0]: cur=(s,g)
        f=cur[1]
    if cur[0]>best:
        best=cur[0]; print(round(time.time()-t,1),best,len(f),[sorted(x) for x in f],flush=True)
        if best==126:
            print(report(cx,f)); break
