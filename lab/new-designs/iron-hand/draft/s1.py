import sys,time,random; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
import shapely
N=72; ST=360/N
def rot(s,a): return affinity.rotate(s,a,origin=(0,0))
def at(s,x,y): return affinity.translate(s,x,y)
def crescent(R,off,tip=1.2):
    return (disc2(R)-at(disc2(R),0,-off)).buffer(-tip).buffer(tip,8)     # horns down, body up at angle 90
def lash(R,a,L,w=3.4):
    t=math.radians(a); c,s=math.cos(t),math.sin(t); return LineString([((R-3)*c,(R-3)*s),((R+L-w/2)*c,(R+L-w/2)*s)]).buffer(w/2,8)
class Pair:
    """clash table of two turning shapes, by a pixel grid in the lens where they meet"""
def table(A,ca,B,cb,px=.6):
    ra=max(math.hypot(*p) for p in A.exterior.coords); rb=max(math.hypot(*p) for p in B.exterior.coords)
    x0=max(ca[0]-ra,cb[0]-rb);x1=min(ca[0]+ra,cb[0]+rb);y0=max(ca[1]-ra,cb[1]-rb);y1=min(ca[1]+ra,cb[1]+rb)
    if x0>=x1 or y0>=y1: return np.zeros((N,N),bool)
    X,Y=np.meshgrid(np.arange(x0,x1+px,px),np.arange(y0,y1+px,px)); X=X.ravel();Y=Y.ravel()
    k=(np.hypot(X-ca[0],Y-ca[1])<ra)&(np.hypot(X-cb[0],Y-cb[1])<rb); X=X[k];Y=Y[k]
    if not len(X): return np.zeros((N,N),bool)
    def ras(S,c):
        out=np.zeros((N,len(X)),"f4")
        for i in range(N):
            t=-math.radians(i*ST); dx,dy=X-c[0],Y-c[1]; out[i]=shapely.contains_xy(S,dx*math.cos(t)-dy*math.sin(t),dx*math.sin(t)+dy*math.cos(t))
        return out
    return (ras(A,ca)@ras(B,cb).T)>0
def static(A,ca,F): 
    if F is None or F.is_empty: return np.zeros(N,bool)
    return np.array([at(rot(A,i*ST),*ca).intersects(F) for i in range(N)])
def free_space(shapes,cents,fix,buf=.35):
    S=[s.buffer(buf,4) for s in shapes]; L,R,M=S; cl,cr,cm=cents
    f=~(table(L,cl,R,cr)[:,:,None]|table(L,cl,M,cm)[:,None,:]|table(R,cr,M,cm)[None,:,:])
    F=None if fix is None else fix.buffer(buf,4)
    for k,(s,c) in enumerate(zip(S,cents)):
        b=static(s,c,F); f&=~b.reshape([N if i==k else 1 for i in range(3)])
    return f
def runs(f,ax):
    """label of the free circular run each cell lies in, along one axis"""
    g=np.moveaxis(f,ax,-1); st=g&~np.roll(g,1,-1); lab=np.cumsum(st.reshape(-1,N),1)
    n=lab[:,-1:].copy(); lab=np.where(lab==0,n,lab); lab=lab+np.arange(len(lab))[:,None]*(N+1)
    return lab.reshape(g.shape)
def bfs(f,src,R=None,maxd=200):
    """number of turns (one piece, any distance) from the source set to every cell"""
    R=R or [runs(f,a) for a in range(3)]; d=np.full(f.shape,-1,"i2"); fr=src&f; d[fr]=0; k=0
    while fr.any() and k<maxd:
        k+=1; new=np.zeros_like(f)
        for a in range(3):
            g=np.moveaxis(fr,a,-1); m=np.zeros((N*N)*(N+1)+N+2,bool); m[R[a][g]]=True
            new|=np.moveaxis(m[R[a]],-1,a)
        fr=new&f&(d<0); d[fr]=k
    return d
MOODS={"happy":(0,0,180),"sad":(35,-35,0),"angry":(-35,35,0),"asleep":(180,180,180),"smug":(0,0,220)}   # mouth: 0 = frown, 180 = smile
def region(m,tol=12):
    o=[]
    for a in MOODS[m]:
        d=(np.arange(N)*ST-a+180)%360-180; o.append(np.abs(d)<=tol)
    return o[0][:,None,None]&o[1][None,:,None]&o[2][None,None,:]
REG={m:region(m) for m in MOODS}
def measure(f):
    R=[runs(f,a) for a in range(3)]; res={}
    for a in("sad","happy","asleep","angry"):
        if not (REG[a]&f).any(): return None
        d=bfs(f,REG[a],R)
        for b in("sad","happy","asleep","angry"):
            if b!=a:
                v=d[REG[b]&f]; v=v[v>=0]; res[a,b]=int(v.min()) if len(v) else None
    return res,f.mean()
