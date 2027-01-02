"""Curled arms on posts, a ship whose mast moves from bay to bay. True outlines, sizes in mm.
Bays are squares of side P. Arms run along the lines between bays and turn on a post at a corner, four clicks a turn."""
import math, numpy as np
from functools import lru_cache
P=26.; RM=4.; R0,R1=4.2,2.8; GAP=.4; POST=6.
DIR=((1,0),(0,1),(-1,0),(0,-1))
@lru_cache(None)
def arm(word,step=2.):
    """word such as 'FFLL': F runs on one corner, L and R turn and then run. Returns discs (x,y,r): a rounded, tapering curl."""
    d=0; p=np.zeros(2); pts=[p.copy()]
    for c in word:
        d=(d+(c=="L")-(c=="R"))%4; p=p+np.array(DIR[d])*P; pts.append(p.copy())
    pts=np.array(pts); 
    for _ in range(3):                                   # round the corners
        q=[pts[0]]
        for a,b in zip(pts[:-1],pts[1:]): q+=[a*.75+b*.25,a*.25+b*.75]
        q.append(pts[-1]); pts=np.array(q)
    L=np.r_[0,np.cumsum(np.hypot(*np.diff(pts,axis=0).T))]; n=int(L[-1]/step)+2; u=np.linspace(0,L[-1],n)
    return np.c_[np.interp(u,L,pts[:,0]),np.interp(u,L,pts[:,1]),R0+(R1-R0)*u/L[-1]]
def turned(word,x,y,ang,step=2.):
    q=arm(word,step); c,s=math.cos(ang),math.sin(ang); return np.c_[x*P+c*q[:,0]-s*q[:,1],y*P+s*q[:,0]+c*q[:,1],q[:,2]]
def hit(a,b,gap=GAP):
    return bool((((a[:,None,0]-b[None,:,0])**2+(a[:,None,1]-b[None,:,1])**2)<(a[:,None,2]+b[None,:,2]+gap)**2).any())
SW=12
@lru_cache(None)
def rest(w,x,y,k): return turned(w,x,y,k*math.pi/2)
@lru_cache(None)
def swept(w,x,y,k): return np.concatenate([turned(w,x,y,(k+j/SW)*math.pi/2) for j in range(SW+1)])
@lru_cache(None)
def rest_rest(w,k,v,dx,dy,l): return hit(rest(w,0,0,k),rest(v,dx,dy,l))
@lru_cache(None)
def turn_rest(w,k,v,dx,dy,l): return hit(swept(w,0,0,k),rest(v,dx,dy,l),GAP-.2)   # k -> k+1 past a resting arm
def mast(i,j): return np.array([[(i+.5)*P,(j+.5)*P,RM]])
@lru_cache(None)
def turn_mast(w,k,dx,dy): return hit(swept(w,0,0,k),mast(dx,dy))
@lru_cache(None)
def step_rest(w,k,dx,dy,h):                              # mast runs from bay (dx,dy) one bay right (h=0) or up (h=1)
    m=np.concatenate([mast(dx+(t if h==0 else 0),dy+(t if h==1 else 0)) for t in np.linspace(0,1,14)]); return hit(rest(w,0,0,k),m,GAP)
@lru_cache(None)
def turn_post(w,k,dx,dy): return hit(swept(w,0,0,k),np.array([[dx*P,dy*P,POST]]))
class Board:
    """arms: (word,x,y). lanes blocked: set of (i,j,h). exit: bay (i,j) and a direction."""
    def __init__(s,nx,ny,arms,walls=(),exit=(0,0),rocks=()):
        s.nx,s.ny,s.arms,s.walls,s.exit,s.rocks=nx,ny,list(arms),set(walls),exit,list(rocks); N=len(s.arms); n=range(N)
        s.static=[[any(turn_post(w,k,X-x,Y-y) for j,(v,X,Y) in enumerate(s.arms) if j!=i) or any(turn_post(w,k,X-x,Y-y) for X,Y in s.rocks) for k in range(4)] for i,(w,x,y) in enumerate(s.arms)]
    def fits(s,ks): return not any(rest_rest(s.arms[i][0],ks[i],s.arms[j][0],s.arms[j][1]-s.arms[i][1],s.arms[j][2]-s.arms[i][2],ks[j]) for i in range(len(ks)) for j in range(i))
    def can_turn(s,st,i,d):
        """d=+1 or -1 click. None if free, else what stops it: an arm number, 'mast' or 'post'."""
        (c,ks)=st; w,x,y=s.arms[i]; k=ks[i] if d>0 else (ks[i]-1)%4
        if s.static[i][k]: return "post"
        for j,(v,X,Y) in enumerate(s.arms):
            if j!=i and turn_rest(w,k,v,X-x,Y-y,ks[j]): return j
        if turn_mast(w,k,c[0]-x,c[1]-y): return "mast"
    def can_step(s,st,d):
        (i,j),ks=st; a,b=i+DIR[d][0],j+DIR[d][1]
        if not(0<=a<s.nx and 0<=b<s.ny): return "shore"
        e=(min(i,a),min(j,b),0 if d%2==0 else 1)
        if e in s.walls: return "reef"
        for n,(w,x,y) in enumerate(s.arms):
            if step_rest(w,ks[n],e[0]-x,e[1]-y,e[2]): return n
    def moves(s,st):
        c,ks=st
        for d in range(4):
            if s.can_step(st,d) is None: yield ("ship","ENWS"[d]),((c[0]+DIR[d][0],c[1]+DIR[d][1]),ks)
        for i in range(len(ks)):
            for d in(1,-1):
                if s.can_turn(st,i,d) is None: yield (i,d),(c,ks[:i]+((ks[i]+d)%4,)+ks[i+1:])
