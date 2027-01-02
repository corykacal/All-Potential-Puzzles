"""Random locally convex subcomplexes of finite covers, realized by Theorem 3 with several moduli."""
import sys,random,itertools,time
sys.path.insert(0,'/home/user/swarm/bar_groups/lab')
import bar_groups as bg
rng=random.Random(int(sys.argv[1]))
t0=time.time(); stats={}
while time.time()-t0<40:
    n=rng.choice((2,3,3,4)); letters='abcd'[:n]
    pairs=[''.join(p) for p in itertools.combinations(letters,2)]
    joined=[p for p in pairs if rng.random()<.6]
    m=rng.choice((2,3)) if n<4 else 2
    q=bg.Quotient(letters,joined,m)
    size=m**(n+len(q.apart))
    if size>800: continue
    # connected random set of edges, then close up squares
    start=q.one; corners={start}; edges=set()
    for _ in range(rng.choice((3,5,8,12,20))):
        x=rng.choice(sorted(corners)); v=rng.choice(letters); s=rng.choice((1,-1))
        y=q.mul(x,q.gen(v,s)); corners.add(y); edges.add((x,v) if s>0 else (y,v))
    change=True
    def end(x,v,s): return q.mul(x,q.gen(v,s))
    def has(x,v,s): return (x,v) in edges if s>0 else (end(x,v,-1),v) in edges
    def add(x,v,s):
        e=(x,v) if s>0 else (end(x,v,-1),v)
        if e in edges: return False
        edges.add(e); corners.add(x); corners.add(end(x,v,s)); return True
    while change:
        change=False
        for x in list(corners):
            out=[(v,s) for v in letters for s in (1,-1) if has(x,v,s)]
            for (u,a),(v,b) in itertools.combinations(out,2):
                if u!=v and frozenset((u,v)) in q.joined:
                    change|=add(end(x,u,a),v,b); change|=add(end(x,v,b),u,a)
    X=bg.Labelled([(x,v,end(x,v,1)) for x,v in edges],joined)
    X.letters=sorted(X.letters)
    assert X.local_isometry()
    for mm in (2,3):
        if mm**(len(X.letters)+sum(frozenset(p) not in X.joined for p in itertools.combinations(X.letters,2)))>3000: continue
        r=X.realize(mm)
        key=(r['embedded'],r['clean'],r.get('piece'))
        stats[key]=stats.get(key,0)+1
        if r.get('piece') is False: print('FAIL',n,joined,m,mm,len(corners),len(edges),r); sys.exit(1)
print(stats)
