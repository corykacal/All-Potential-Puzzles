# forced_minima and smaller_minima: all planes that keep every old interval; chain-union count
import itertools
from pysat.solvers import Cadical153
def close(im):
    V=sorted(set(im)|{x for p in im.values() for x in p}); lt={(a,b) for b in im for a in im[b]}
    for k in V:
        for i in V:
            for j in V:
                if (i,k) in lt and (k,j) in lt: lt.add((i,j))
    return V,lt
big=dict(W='wl',a='l',L='an',b='r',R='bn',Q='rq',H='WLRQ',U='Wm',V='Qm')
small=dict(W='l',Q='r',a='l',b='r',L='an',R='bn',U='Wm',V='Qm',H='WLRQ')
def planes(V,lt,extra=()):
    n=len(V); S=Cadical153(); id={}; c=itertools.count(1)
    for r in (0,1):
        for i,j in itertools.combinations(V,2):
            x=next(c); id[r,i,j]=x; id[r,j,i]=-x
        for i,j,k in itertools.permutations(V,3): S.add_clause([-id[r,i,j],-id[r,j,k],id[r,i,k]])
        for a,b in lt: S.add_clause([id[r,a,b]])
    # interval preservation: a<=b old, x outside [a,b]: not (a<x<b in both)
    le=lt|{(v,v) for v in V}
    for a,b in lt:
        for x in V:
            if (a,x) in le and (x,b) in le: continue
            # violate if a<x in both and x<b in both
            S.add_clause([-id[0,a,x],-id[1,a,x],-id[0,x,b],-id[1,x,b]])
    return S,id
for name,im in(('fifteen',big),('thirteen',small)):
    V,lt=close(im); S,id=planes(V,lt); res=[]
    while S.solve() and len(res)<2000:
        m=set(S.get_model()); ex={(a,b) for a in V for b in V if a!=b and id[0,a,b] in m and id[1,a,b] in m}-lt
        res.append(ex); S.add_clause([-l for l in m])
    print(name,len(V),'settings',len(lt),'prescribed pairs; ordered planes',len(res),'extra arrows',sorted({tuple(sorted(a+b for a,b in e)) for e in res}))
    if name=='thirteen':
        cu=0;tot=0
        for mask in range(1,1<<len(V)):
            s=[v for i,v in enumerate(V) if mask>>i&1]; tot+=1
            inc=lambda a,b:(a,b) in lt or (b,a) in lt
            # disjoint union of chains: comparability is transitive
            if all(inc(a,c) for b in s for a,c in itertools.combinations([x for x in s if x!=b and inc(x,b)],2)): cu+=1
        print('nonempty subsets',tot,'disjoint unions of chains',cu,'others',tot-cu)
        mins=[v for v in V if not any((u,v) in lt for u in V)]; print('minimal',mins)
        fail=0
        for mask in range(1,1<<len(V)):
            s=[v for i,v in enumerate(V) if mask>>i&1]; l={(a,b) for a,b in lt if a in s and b in s}
            if len(s)<12 : continue
            S,id=planes(s,l); mn=[v for v in s if not any((u,v) in l for u in s)]
            for a,b in itertools.permutations(mn,2): S.add_clause([-id[0,a,b],-id[1,a,b]])
            print(len(s),'missing',set(V)-set(s),'plane with incomparable minima',S.solve())
