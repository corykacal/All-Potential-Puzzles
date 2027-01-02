# genus spectrum of closed surface components with 5 bars in a small box
from sat4 import *
import collections, random
def setup(sizes):
    B=build(sizes); N=len(sizes)
    extra=[]
    for p in B['pts']:
        for i,j,k in combinations(range(N),3):
            if p[i]+1<sizes[i] and p[j]+1<sizes[j] and p[k]+1<sizes[k]:
                a,b,c=B['S'].get((p,i,j)),B['S'].get((p,i,k)),B['S'].get((p,j,k))
                extra.append([-a,-b,-c])
    return B,extra
def deg5_clause(B,sizes,u,link):
    out=[]
    k=len(link)
    for a in range(k):
        i,d=link[a]; j,dd=link[(a+1)%k]; v=B['sq'](u,i,d,j,dd)
        if v is None: return None
        out.append([v])
    return out
def run(sizes,u,link,tmax=20,stats=None,ex=None,seed=0):
    B,extra=setup(sizes); N=len(sizes); L=B['L']
    c0=deg5_clause(B,sizes,u,link)
    if c0 is None: return 'out'
    s=Solver(name='cadical153',bootstrap_with=B['cl']+extra+c0)
    t=time.time(); it=0
    while s.solve():
        it+=1
        m=set(x for x in s.get_model() if x>0)
        P=[p for p in B['pts'] if L[p] in m]
        for c in components(P):
            if u in c:
                lk=links(c,sizes)
                if any(len(lk[p][0])!=1 for p in c):
                    key=('pinched',)
                else:
                    e=euler(c); key=('surface',e)
                stats[key]+=1
                if key not in ex or len(ex[key][1])>len(c): ex[key]=(sizes,c)
                s.add_clause([-L[p] for p in c])
        if time.time()-t>tmax: return ('timeout',it)
    return ('done',it)
if __name__=='__main__':
    sizes=eval(sys.argv[1]); tmax=float(sys.argv[2])
    stats=collections.Counter(); ex={}
    from types4 import cycle_types
    links5=[[(0,1),(1,1),(2,1),(3,1),(4,1)],[(0,1),(1,1),(0,-1),(2,1),(3,1)]]
    import itertools
    t0=time.time()
    for link in links5:
        for perm in itertools.permutations(range(5)):
            for u in product(*[range(x) for x in sizes]):
                if time.time()-t0>float(sys.argv[3]): break
                l2=[(perm[i],d) for i,d in link]
                r=run(sizes,u,l2,tmax,stats,ex)
                if r!='out' and r[1]>0: print(u,l2,r,dict(stats),flush=True)
    import json
    for k,v in ex.items(): print(k,len(v[1]),v[1] if k!=('pinched',) else '')
