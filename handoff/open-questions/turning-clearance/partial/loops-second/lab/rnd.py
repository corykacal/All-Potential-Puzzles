import sys,time,random
from single_piece_squares import *
def rand_shape(rng,k,d):
    s={(0,)*d}
    while len(s)<k:
        c=list(rng.choice(sorted(s))); a=rng.randrange(d); c[a]+=rng.choice((-1,1)); s.add(tuple(c))
    return frozenset(s)
def line_convex(s):
    for a in range(len(next(iter(s)))):
        L={}
        for c in s: L.setdefault(c[:a]+c[a+1:],[]).append(c[a])
        if any(max(v)-min(v)+1!=len(v) for v in L.values()): return False
    return True
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); T=float(sys.argv[2]); t=time.time(); stats={}
    while time.time()-t<T:
        d=rng.choice((2,2,3))
        size=rng.choice([(4,4),(5,4),(5,5),(4,3)] if d==2 else [(3,3,2),(3,3,3),(4,3,2),(4,2,2)])
        room=set(box(*size)); 
        for c in rng.sample(sorted(room),rng.randrange(0,5)): room.discard(c)
        n=rng.choice((2,2,3,3,4))
        parts=[rand_shape(rng,rng.choice((1,2,3,4,5,6,7,8)),d) for _ in range(n)]
        if sum(map(len,parts))>len(room)-1: continue
        P=Puzzle(room,parts)
        if not 2<=len(P.legal)<=1200: continue
        c=compare(P); R=repaired(P); r=(R.pieces(),R.loops())
        assert r==(c['pieces'],c['loops']),(room,parts,c,r)
        conv=all(map(line_convex,parts))
        bad=c['pieces']!=c['single_pieces'] or c['extra'] or c['missed']
        if d==2 and conv: assert not bad,(room,parts,c)
        key=(d,conv,c['pieces']!=c['single_pieces'],c['extra']>0,c['missed']>0)
        stats[key]=stats.get(key,0)+1
        if d==3 and conv and bad: print('3D convex fails',sorted(room),[sorted(p) for p in parts],c)
    for k,v in sorted(stats.items()): print(k,v)
