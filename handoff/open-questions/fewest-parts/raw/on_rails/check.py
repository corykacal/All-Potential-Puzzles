import sys,random,time,itertools
import numpy as np
from collections import Counter
sys.path.insert(0,'raw/on_rails')
def check(legal,label,names,n,edges,say=''):
    """Stations, corridors and the whole against the puzzle."""
    t0=time.time()
    assert ((label>0)==legal).all(), ((label>0)!=legal).sum()
    k=len(names); isst=np.array([False]+[len(x)==2 for x in names[1:]])
    ends=[set()]+[({x} if len(x)==2 else {x[0],x[1]}) for x in names[1:]]
    touch=set()
    for ax in range(3):
        a=label[tuple(slice(0,-1) if i==ax else slice(None) for i in range(3))]; b=label[tuple(slice(1,None) if i==ax else slice(None) for i in range(3))]
        m=(a>0)&(b>0)&(a!=b)
        touch|=set(np.unique(a[m].astype(np.int64)*k+b[m]).tolist())
    touch={tuple(sorted(divmod(x,k))) for x in touch}
    seen=Counter()
    for a,b in touch:
        assert isst[a]!=isst[b],(names[a],names[b])
        s,c=(a,b) if isst[a] else (b,a)
        assert names[s] in ends[c],(names[s],names[c]); seen[c]+=1
    bad=[names[c] for c in range(1,k) if not isst[c] and seen[c]!=2]
    assert not bad,bad[:5]
    L=label; chi=np.zeros(k,int); tot=0
    for dims in itertools.product((0,1),repeat=3):
        cor=[L[tuple(slice(o,L.shape[i]-(d-o)) for i,(o,d) in enumerate(zip(off,dims)))] for off in itertools.product(*[range(d+1) for d in dims])]
        full=np.ones(cor[0].shape,bool)
        for c in cor: full&=c>0
        cor=[c[full] for c in cor]
        same=np.ones(cor[0].shape,bool)
        for c in cor: same&=c==cor[0]
        s=(-1)**sum(dims); tot+=s*len(same); chi+=s*np.bincount(cor[0][same],minlength=k)
        # no cube contains two states
        if not same.all():
            C=np.stack([c[~same] for c in cor]); S=np.where(isst[C],C,0); M=S.max(0)
            assert ((S==0)|(S==M)).all()
    assert (chi[1:]==1).all(), [(names[i],chi[i]) for i in range(1,k) if chi[i]!=1][:10]
    P=np.pad(L,1); sh=P.shape; flat=P.ravel(); pos=np.flatnonzero(flat); num=np.zeros(len(flat),np.int32); num[pos]=np.arange(1,len(pos)+1)
    D=(1,sh[2],sh[1]*sh[2]); root=np.arange(len(pos)+1)
    E=[]
    for d in D:
        q=pos+d; m=flat[q]==flat[pos]; E.append(np.stack([num[pos[m]],num[q[m]]]))
    E=np.concatenate(E,1)
    while E.shape[1]:
        a,b=root[E[0]],root[E[1]]; lo,hi=np.minimum(a,b),np.maximum(a,b)
        m=lo!=hi
        if not m.any(): break
        E=E[:,m]; np.minimum.at(root,hi[m],lo[m])
        while True:
            r2=root[root]
            if (r2==root).all(): break
            root=r2
    comps=Counter(flat[pos[np.unique(root[1:])-1]].tolist())
    bad=[(names[i],comps[i]) for i in range(1,k) if comps[i]!=1]
    assert not bad,bad[:10]
    def solid(S):
        S=np.pad(S,1); free=~S; out=np.zeros_like(S); out[0]=out[-1]=True
        out[:,0]=out[:,-1]=True; out[:,:,0]=out[:,:,-1]=True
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
    po=np.nonzero(L); lab=L[po]; o=np.argsort(lab,kind='stable'); cuts=np.searchsorted(lab[o],range(1,k+1))
    for c in range(1,k):
        idx=o[cuts[c-1]:cuts[c]]; co=[po[a][idx] for a in range(3)]; lo=[a.min() for a in co]
        S=np.zeros([a.max()-l+1 for a,l in zip(co,lo)],bool); S[tuple(a-l for a,l in zip(co,lo))]=True
        assert solid(S),names[c]
    moves=Counter(frozenset(x[1] for x in ends[c]) for c in range(1,k) if not isst[c])
    assert set(moves)=={frozenset(e) for e in edges} and len(moves)==sum(moves.values()),(set(moves)^{frozenset(e) for e in edges})
    assert {x[1] for x in names[1:] if len(x)==2}==set(range(n))
    assert tot==n-len(edges),(tot,n,len(edges))
    print('ok',say,'states',n,'moves',len(edges),'bars',legal.shape,'poses',int(legal.sum()),'%.1fs'%(time.time()-t0),flush=True)
