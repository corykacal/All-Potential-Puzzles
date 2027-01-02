import sys; sys.path.insert(0,'/home/user/swarm/bar_groups/scratch')
import itertools
E=list(itertools.combinations(range(4),2))
def walk(fs):
    adj={}
    for f in fs:
        a,b=E[f]; adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    if not adj: return ''
    v=min(adj); out=[v]; prev=None
    while True:
        n=[w for w in adj[out[-1]] if w!=prev]
        prev=out[-1]; w=n[0]
        if w==out[0]: break
        out.append(w)
    assert len(out)==len(fs),(fs,out)
    return ''.join(map(str,out))
for name,sq in (('g2',[(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 4), (2, 0), (2, 1), (2, 3), (3, 0), (3, 2), (3, 4), (4, 0), (4, 1), (4, 3)]),
 ('n6',[(0, 0), (0, 1), (0, 4), (0, 5), (1, 0), (1, 2), (1, 3), (1, 5), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 2), (3, 3), (3, 5), (4, 1), (4, 2), (4, 3), (4, 4)])):
    print(name,tuple(walk([f for e,f in sq if e==k]) for k in range(6)))
