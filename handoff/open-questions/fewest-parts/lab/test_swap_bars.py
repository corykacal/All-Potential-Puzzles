import sys,random,time,itertools
import numpy as np
from collections import Counter
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import swap_bars as sb
def check(g,q,edges):
    atoms=[list(range(g*u,g*u+g)) for u in range(q)]
    t0=time.time()
    A,B,C,legal,label,names=sb.build(g,atoms,edges)
    print(legal.shape,legal.sum(),'labels',len(names)-1,time.time()-t0)
    assert ((label>0)==legal).all(), ((label>0)!=legal).sum()
    k=len(names); isst=np.array([0]+[len(x)==2 for x in names[1:]])
    ends=[set()]+[({x} if len(x)==2 else {x[0],x[1]}) for x in names[1:]]
    sid=np.array([[0,0]]+[[names.index(e) for e in sorted(s,key=str)]*(1 if len(s)==2 else 2) for s in ends[1:]]) if k<3000 else None
    # steps
    touch=set()
    for ax in range(3):
        a=np.take(label,range(label.shape[ax]-1),ax); b=np.take(label,range(1,label.shape[ax]),ax)
        m=(a>0)&(b>0)&(a!=b)
        touch|=set(map(tuple,np.unique(np.stack([np.minimum(a[m],b[m]),np.maximum(a[m],b[m])],1),axis=0)))
    seen=Counter()
    for a,b in touch:
        assert isst[a]!=isst[b],(names[a],names[b])
        s,c=(a,b) if isst[a] else (b,a)
        assert names[s] in ends[c],(names[s],names[c]); seen[c]+=1
    assert all(seen[c]==2 for c in range(1,k) if not isst[c])
    # cubes with both ends: none (checked by corner sets of diagonals)
    def cubes_(arr_eq):
        pass
    L=label; chi=np.zeros(k,int); tot=0
    import itertools as it
    for dims in it.product((0,1),repeat=3):
        cor=[L[tuple(slice(o,L.shape[i]-(d-o)) for i,(o,d) in enumerate(zip(off,dims)))] for off in it.product(*[range(d+1) for d in dims])]
        full=np.ones(cor[0].shape,bool); same=np.ones(cor[0].shape,bool)
        for c in cor: full&=c>0; same&=c==cor[0]
        s=(-1)**sum(dims); tot+=s*full.sum(); chi+=s*np.bincount(cor[0][full&same],minlength=k)
        for c in cor[1:]:
            for d in cor: 
                assert not (full&(c!=d)&(isst[c]>0)&(isst[d]>0)).any()
    assert (chi[1:]==1).all(), [(names[i],chi[i]) for i in range(1,k) if chi[i]!=1][:10]
    # connected
    P=np.pad(L,1); sh=P.shape; F=P.ravel().tolist(); D=(1,-1,sh[2],-sh[2],sh[1]*sh[2],-sh[1]*sh[2])
    done=bytearray(len(F)); comps=Counter()
    for p in np.flatnonzero(P).tolist():
        if done[p]: continue
        done[p]=1; c=F[p]; comps[c]+=1; st=[p]
        while st:
            a=st.pop()
            for d in D:
                b=a+d
                if F[b]==c and not done[b]: done[b]=1; st.append(b)
    assert all(comps[i]==1 for i in range(1,k)), [(names[i],comps[i]) for i in comps if comps[i]!=1][:10]
    # cavities
    def solid(S):
        S=np.pad(S,1); free=~S; out=np.zeros_like(S); out[0]=True; n0=-1
        out[:,0]=out[:,-1]=True; out[:,:,0]=out[:,:,-1]=True; out[-1]=True
        while True:
            w=out.copy()
            for ax in range(3):
                v=w.copy(); i=[slice(None)]*3; j=list(i); i[ax]=slice(1,None); j[ax]=slice(None,-1)
                v[tuple(i)]|=w[tuple(j)]; v[tuple(j)]|=w[tuple(i)]; w=v
            w&=free
            if (w==out).all(): break
            out=w
        return (out==free).all()
    assert solid(legal)
    pos=np.nonzero(L); lab=L[pos]; o=np.argsort(lab,kind='stable'); cuts=np.searchsorted(lab[o],range(1,k+1))
    for c in range(1,k):
        idx=o[cuts[c-1]:cuts[c]]; co=[pos[a][idx] for a in range(3)]; lo=[a.min() for a in co]
        S=np.zeros([a.max()-l+1 for a,l in zip(co,lo)],bool); S[tuple(a-l for a,l in zip(co,lo))]=True
        assert solid(S),names[c]
    V=sum(isst); E=k-1-V
    assert tot==V-E,(tot,V,E)
    # right puzzle
    moves=Counter(frozenset(ends[c]) for c in range(1,k) if not isst[c]); n=g*q; lev=len(sb.reading(g)[2])
    want={frozenset([('s',a),('s',b)]) for a,b in edges}|{frozenset([('s',a),(h,j)]) for a in range(n) for h in 'xy' for j in range(lev)}
    assert set(moves)==want and max(moves.values())==1 and V==n+2*lev
    print('ok',g,q,len(edges),'states',V,'moves',E,time.time()-t0,flush=True)
if __name__=='__main__':
    # python -B lab/test_swap_bars.py [width tubes seed density]
    cases=[(int(a),int(b),int(c),float(d)) for a,b,c,d in [sys.argv[1:5]]] if len(sys.argv)>4 else [(1,3,1,.5),(2,1,1,.5),(2,2,1,.5)]
    for g,q,seed,d in cases:
        rng=random.Random(seed)
        check(g,q,[e for e in itertools.combinations(range(g*q),2) if rng.random()<d])
