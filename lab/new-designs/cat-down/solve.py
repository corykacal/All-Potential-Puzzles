"""Solve the real rule: two round necks in the cut slots, a rigid cat, the grass. Free sliding and turning, both paws at once allowed."""
from board import *
import shapely, random, statistics
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
CELL=.25; X0,Y0=-95,-42; NX,NY=int(190/CELL),int(175/CELL); NT=720
gx,gy=X0+CELL*np.arange(NX),Y0+CELL*np.arange(NY)
PAIRS=[(a,b) for a in range(len(NODES)) for b in range(len(NODES)) if a!=b and abs(math.dist(NODES[a],NODES[b])-L)<1]
OUT=len(PAIRS); RAD=6.5      # a paw this near a fork counts as standing on it
def model(arcs,play=SLOT-NECK,ground=True,birds=()):
    """places (both paws on forks) and the moves between them, from a flood fill of x, y and angle"""
    free=slots(arcs,play); XX,YY=np.meshgrid(gx,gy,indexing="ij"); F=shapely.contains_xy(free,XX,YY)
    ii,jj=np.nonzero(F); sil,_=cat_outline(); hull=np.array(sil.exterior.coords)
    R=[];P=[]; A=np.c_[gx[ii],gy[jj]]; FX,FY=[],[]
    for t in range(NT):
        th=2*math.pi*t/NT; c,s=math.cos(th),math.sin(th)
        fi=np.rint((A[:,0]+L*c-X0)/CELL).astype(int); fj=np.rint((A[:,1]+L*s-Y0)/CELL).astype(int)
        ok=(fi>=0)&(fi<NX)&(fj>=0)&(fj<NY); ok[ok]=F[fi[ok],fj[ok]]
        if ground: ok&=A[:,1]+(hull@[s,c]).min()>=GROUND-.3
        for bx,by in birds:
            o=np.nonzero(ok)[0]; dx,dy=bx-A[o,0],by-A[o,1]
            ok[o[shapely.contains_xy(sil.buffer(6.4),c*dx+s*dy,c*dy-s*dx)]]=False
        o=np.nonzero(ok)[0]; R.append(np.c_[ii[o],jj[o],np.full(len(o),t)])
    R=np.concatenate(R); n=len(R); key=(R[:,0]*NY+R[:,1])*NT+R[:,2]; o=np.argsort(key); R,key=R[o],key[o]
    hx,hy,th=gx[R[:,0]],gy[R[:,1]],2*math.pi*R[:,2]/NT; fx,fy=hx+L*np.cos(th),hy+L*np.sin(th)
    I,J=[],[]
    for di in(-1,0,1):
        for dj in(-1,0,1):
            for dt in(0,1):
                if dt==0 and (di,dj)<=(0,0): continue
                k2=((R[:,0]+di)*NY+R[:,1]+dj)*NT+(R[:,2]+dt)%NT; p=np.searchsorted(key,k2); p[p==n]=0
                m=key[p]==k2; I.append(np.nonzero(m)[0]); J.append(p[m])
    I,J=np.concatenate(I),np.concatenate(J)
    nd=np.array(NODES); near_=lambda x,y:(lambda D:np.where(D.min(1)<RAD,D.argmin(1),-1))(np.hypot(x[:,None]-nd[:,0],y[:,None]-nd[:,1]))
    h,f=near_(hx,hy),near_(fx,fy); pid=np.full((len(NODES),)*2,-1)
    for k,(a,b) in enumerate(PAIRS): pid[a,b]=k
    pl=np.where((h>=0)&(f>=0),pid[h,f],-1); pl[(hy<EDGE-FRONT-.5)&(fy<EDGE-FRONT-.5)]=OUT
    same=((pl[I]<0)&(pl[J]<0)); _,comp=connected_components(coo_matrix((np.ones(same.sum()),(I[same],J[same])),(n,n)),False)
    touch={}; G={}
    for a,b in zip(I,J):
        pa,pb=pl[a],pl[b]
        if pa>=0 and pb>=0:
            if pa!=pb: G.setdefault(pa,set()).add(pb); G.setdefault(pb,set()).add(pa)
        elif pa>=0: touch.setdefault(comp[b],set()).add(pa)
        elif pb>=0: touch.setdefault(comp[a],set()).add(pb)
    for s in touch.values():
        for a in s: G.setdefault(a,set()).update(s-{a})
    return {int(a):sorted(map(int,v)) for a,v in G.items()},n
def far(G,g):
    D={g:0}; q=deque([g])
    while q:
        p=q.popleft()
        for c in G.get(p,()):
            if c not in D: D[c]=D[p]+1; q.append(c)
    return D
name=lambda p:"down" if p==OUT else "%d>%d"%PAIRS[p]
angle=lambda p:0 if p==OUT else round(math.degrees(math.atan2(NODES[PAIRS[p][1]][1]-NODES[PAIRS[p][0]][1],NODES[PAIRS[p][1]][0]-NODES[PAIRS[p][0]][0])))%360
def route(G,a,b):
    D=far(G,b); r=[a]
    while r[-1]!=b: r.append(min(G[r[-1]],key=lambda c:D.get(c,9**9)))
    return r
def play(G,s,g,tries=400,cap=20000,low=0,seed=1):
    """median moves of a player who never goes straight back; with chance `low` they take the lowest way on offer"""
    rnd=random.Random(seed); out=[]; y=lambda p:-99 if p==OUT else NODES[PAIRS[p][0]][1]+NODES[PAIRS[p][1]][1]
    for _ in range(tries):
        p,l,n=s,None,0
        while p!=g and n<cap:
            o=[c for c in G[p] if c!=l] or G[p]; l,p=p,(min(o,key=lambda c:(y(c),rnd.random())) if rnd.random()<low else rnd.choice(o)); n+=1
        out.append(n)
    return statistics.median(out),sum(n<=40 for n in out)/tries
def report(arcs,start,full=True,**k):
    s=PAIRS.index(start); G,n=model(arcs,**k); D=far(G,OUT)
    if s not in D: print("no way down"); return G,None
    r=route(G,s,OUT); forks=sum(len(G[p])-(i>0)>=2 for i,p in enumerate(r[:-1]))
    print("shortest",D[s],"places",len(D),"poses",n,"real choices on the way",forks,"| choices per place %.2f"%statistics.mean(len(G[p]) for p in D),"| dead ends",sum(len(G[p])==1 for p in D if p!=OUT))
    if full:
        print("route"," ".join("%s@%d"%(name(p),angle(p)) for p in r)); print("random play, median and share done in 40:",play(G,s,OUT)," mostly downward:",play(G,s,OUT,low=.7)," always downward:",play(G,s,OUT,low=1))
        w=PAIRS.index((EXR,EXL)); G2,_=model(arcs,ground=True); E=far(G2,s); print("upside down over the way out after",E.get(w),"moves")
    return G,D[s]
if __name__=="__main__":
    a,s=BOARD["arcs"],BOARD["start"]
    G,d=report(a,s)
    for p in (.1,.2,.5): print("play %.2f:"%p,end=" "); report(a,s,False,play=p)
    print("without the grass:",end=" "); report(a,s,False,ground=False)
