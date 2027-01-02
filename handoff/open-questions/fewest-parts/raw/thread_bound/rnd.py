import numpy as np, itertools, random, sys, math
def run(n,seed,mode):
    rng=random.Random(seed)
    E={e:i for i,e in enumerate(itertools.combinations(range(n),2))}
    tris=list(itertools.combinations(range(n),3)); rng.shuffle(tris)
    target=(n-1)*(n-2)//2
    # incremental rank over GF(p) large prime for independence (approx rational)
    p=1000003
    basis={}  # pivot -> row (dict)
    chosen=[]; deg=np.zeros(len(E),int)
    def reduce(v):
        v=dict(v)
        while v:
            piv=max(v)
            if piv in basis:
                b=basis[piv]; c=v[piv]*pow(b[piv],p-2,p)%p
                for k,x in b.items():
                    nv=(v.get(k,0)-c*x)%p
                    if nv: v[k]=nv
                    else: v.pop(k,None)
            else: return v,piv
        return None,None
    order=tris
    if mode=='lowdeg':
        pass
    while len(chosen)<target:
        best=None
        cand = order if mode!='lowdeg' else sorted(order,key=lambda t:(sum(deg[E[e]]>=2 for e in itertools.combinations(t,2)),rng.random()))[:200]
        for t in cand:
            a,b,c=t
            v={E[(b,c)]:1,E[(a,c)]:p-1,E[(a,b)]:1}
            r,piv=reduce(v)
            if r is not None:
                basis[piv]=r; chosen.append(t)
                for e in itertools.combinations(t,2): deg[E[e]]+=1
                order=[x for x in order if x!=t]
                break
        else: break
    s=int(np.maximum(deg-2,0).sum())
    # boundary matrix
    B=np.zeros((len(E),len(chosen)))
    for j,(a,b,c) in enumerate(chosen):
        B[E[(b,c)],j]=1;B[E[(a,c)],j]=-1;B[E[(a,b)],j]=1
    # remove star-tree edges (0,i)
    rows=[E[e] for e in E if e[0]!=0]
    sign,ld=np.linalg.slogdet(B[rows,:])
    return s, ld/math.log(2), np.bincount(deg)
for n in [8,10,12,14]:
    for mode in ['rand','lowdeg']:
        s,l,bc=run(n,1,mode); print(n,mode,s,round(l,2),round(l/s,3) if s else None,bc)
