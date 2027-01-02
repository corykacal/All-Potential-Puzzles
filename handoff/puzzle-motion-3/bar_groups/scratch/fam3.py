import sys,random,time
sys.path.insert(0,'/home/user/swarm/bar_groups/lab')
from bar_groups import *
cx=Complex(*bars_to_squares(*GENUS_TWO))
cross=cx.crossings()
def maps_of(f): return [cx.regions(x) for x in f]
def score(f):
    maps=maps_of(f)
    return len({tuple(m[v] for m in maps) for v in cx.corners})
def okmerge(f,g): return all(frozenset((a,b)) not in cross for a in f for b in g)
rng=random.Random(int(sys.argv[1]))
t=time.time(); seen={}
while time.time()-t<45:
    f=[frozenset([w]) for w in cx.walls]
    while True:
        pairs=[(i,j) for i in range(len(f)) for j in range(i) if okmerge(f[i],f[j]) and cx._simple(f[i]|f[j])]
        if not pairs: break
        rng.shuffle(pairs); cur=None
        for i,j in pairs[:12]:
            g=[x for k,x in enumerate(f) if k not in(i,j)]+[f[i]|f[j]]
            s=score(g)
            if cur is None or s>cur[0]: cur=(s,g)
        f=cur[1]
    if cur[0]==126:
        r=report(cx,f)
        m,pose=cx.machine(f)
        every=set(m.poses()); e={frozenset((p,q)) for p in every for _,q in m.steps(p)}; sq=squares_of(m,every)
        key=(r['exact'],r['parts'],r['poses'],len(e),len(sq))
        if key not in seen:
            seen[key]=f; print(round(time.time()-t,1),key,[sorted(x) for x in f],flush=True)
print(sorted(seen))
