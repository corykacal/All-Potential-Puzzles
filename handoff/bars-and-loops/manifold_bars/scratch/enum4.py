# enumerate all closed-surface machines with 4 bars in a box, R = exact projections of P; test whether each component is a product of two planar rings
from sat4 import *
def enum(sizes,limit=100000,nontorus=True):
    B=build(sizes); N=4; s=Solver(name='cadical153',bootstrap_with=B['cl'])
    R=B['R'];L=B['L']
    # R entry true implies a supporting legal p
    for (i,j,a,b),v in R.items():
        s.add_clause([-v]+[L[p] for p in B['pts'] if p[i]==a and p[j]==b])
    s.add_clause([L[p] for p in B['pts']])
    # every bar uses its lowest position (translation symmetry)
    for i in range(N): s.add_clause([L[p] for p in B['pts'] if p[i]==0])
    res=[]
    while s.solve():
        m=set(x for x in s.get_model() if x>0)
        P=[p for p in B['pts'] if L[p] in m]
        res.append(P)
        s.add_clause([-v if v in m else v for v in R.values()])
        if len(res)>=limit: break
    return res
def product_type(comp):
    """is comp = C(ab) x C(cd)?"""
    for (a,b),(c,d) in (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))):
        X={(p[a],p[b]) for p in comp}; Y={(p[c],p[d]) for p in comp}
        if len(X)*len(Y)==len(comp): return (a,b),(c,d),len(X),len(Y)
    return None
if __name__=='__main__':
    sizes=eval(sys.argv[1])
    t=time.time(); res=enum(sizes)
    import collections
    C=collections.Counter(); ex={}
    for P in res:
        lk=links(P,sizes)
        bad=[p for p in P if len(lk[p][0])!=1]
        cs=components(P)
        key=(len(cs),len(bad)>0,tuple(sorted((len(c),euler(c),product_type(c) is not None) for c in cs)))
        C[key]+=1; ex.setdefault(key,P)
    print(sizes,len(res),round(time.time()-t,1))
    for k,v in sorted(C.items(),key=str): print(v,k)
