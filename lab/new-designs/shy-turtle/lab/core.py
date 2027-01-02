import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
import math, numpy as np, shapely
from shapely.geometry import Polygon, LineString, Point
from shapely.ops import unary_union
from shapely import affinity
def rots(shape, A): return [affinity.rotate(shape, 360*k/A, origin=(0,0)) for k in range(A)]
def tables(shape, n, rs, A, posts=None, gap=.35, kinds=None):
    """shape: outline with pivot at 0, pointing along +x = straight outward. Returns S[r,a], P[r,a,b] neighbours, Q opposite (n=4)."""
    s=shape.buffer(gap,8)
    al=2*math.pi/n
    base=rots(s,A)
    S=np.ones((len(rs),A),bool)
    P=np.zeros((len(rs),A,A),bool); Q=None
    if n==4: Q=np.zeros((len(rs),A,A),bool)
    for i,r in enumerate(rs):
        a=np.array([affinity.translate(g,r,0) for g in base],dtype=object)
        b=np.array([affinity.rotate(g,360/n,origin=(0,0)) for g in a],dtype=object)
        P[i]=~shapely.intersects(a[:,None],b[None,:])
        if n==4:
            o=np.array([affinity.rotate(g,180,origin=(0,0)) for g in a],dtype=object)
            Q[i]=~shapely.intersects(a[:,None],o[None,:])
        if posts is not None: S[i]=~shapely.intersects(a,posts)
    return S,P,Q
def free(S,P,Q,n):
    if n==3:
        F=P[:,:,:,None]&P[:,None,:,:]&np.transpose(P,(0,2,1))[:,:,None,:]
        F=F&S[:,:,None,None]&S[:,None,:,None]&S[:,None,None,:]
    else:
        F=P[:,:,:,None,None]&P[:,None,:,:,None]
        F&=P[:,None,None,:,:]
        F&=np.transpose(P,(0,2,1))[:,:,None,None,:]
        F&=Q[:,:,None,:,None]; F&=Q[:,None,:,None,:]
        F&=S[:,:,None,None,None]; F&=S[:,None,:,None,None]; F&=S[:,None,None,:,None]; F&=S[:,None,None,None,:]
    return F
def segs(F):
    """for each axis an id of the straight free run through every state; angles wrap round"""
    out=[]
    for ax in range(F.ndim):
        G=np.moveaxis(F,ax,-1).reshape(-1,F.shape[ax]); m,L=G.shape
        st=G.copy(); st[:,1:]&=~G[:,:-1]
        if ax>0: st[:,0]=G[:,0]
        ids=np.cumsum(st.ravel()).reshape(m,L)
        if ax>0:   # join last run to first
            wrap=G[:,0]&G[:,-1]&~G.all(1)
            last=ids[:,-1].copy(); first=ids[:,0].copy()
            rows=np.flatnonzero(wrap)
            if len(rows):
                sub=ids[rows]; sub=np.where(sub==last[rows][:,None],first[rows][:,None],sub); ids[rows]=sub
        ids=np.where(G,ids,0)
        ids=np.moveaxis(ids.reshape([F.shape[k] for k in range(F.ndim) if k!=ax]+[L]),-1,ax)
        out.append((ids.ravel().astype(np.int32),int(ids.max())+1))
    return out
def depth(F, goal, sg=None, maxd=200):
    """slides from any goal state; -1 where unreachable"""
    sg=sg or segs(F); f=F.ravel(); D=np.full(f.shape,-1,np.int16); cur=goal.ravel()&f; D[cur]=0; d=0
    seen=[np.zeros(k,bool) for _,k in sg]
    idx=np.flatnonzero(cur)
    while len(idx) and d<maxd:
        new=np.zeros(f.shape,bool)
        for (ids,k),sn in zip(sg,seen):
            mk=np.zeros(k,bool); mk[ids[idx]]=True; mk[0]=False; mk&=~sn; sn|=mk
            if mk.any(): new|=mk[ids]
        new&=(D<0)&f; d+=1; D[new]=d; idx=np.flatnonzero(new)
    return D.reshape(F.shape)
