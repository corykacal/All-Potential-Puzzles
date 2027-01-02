import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
import numpy as np, math
N=160
RE,RI0,RI1,RO0,RO1,RC,RP=37.0,37.5,40.7,41.2,44.6,45.2,49.6      # eye, inner lids, outer lids, cavity, knob top
AZ=27.0; ROW=[10,31,56]; COL=[0,16,50]; PR,SR=3.2,3.6
W_IN,W_OUT=53,55
def sph(r,n=N): return Manifold.sphere(r,n)
def lune(r1,r0,a,b):
    s=sph(r1)-sph(r0); A,B=math.radians(a),math.radians(b)
    return s.trim_by_plane((0,math.cos(A),-math.sin(A)),0).trim_by_plane((0,-math.cos(B),math.sin(B)),0)
def rx(m,d): return m.rotate((-d,0,0))       # + lifts the front edge toward +Y
def ry(m,d): return m.rotate((0,d,0))        # + swings toward +X
def spoke(r,r0,r1,n=24): return rod(r,r1-r0,n).translate([0,0,r0])
def at(m,el,az): return rx(ry(m,az),el)      # az about Y first, then elevation about X
def stud(el,az): return at(join(spoke(PR,RI0+.8,RP-1.6,40),rod(PR,1.6,40,2.0).translate([0,0,RP-1.6])),el,az)
def maze_cut(bits,up,side,r=SR):
    """slot swept by the knob of the upper (up=1) or lower (-1) lid in the frame of the outer lid on side -1 (left) or 1"""
    out=[]
    def pos(el,g): return ry(at(spoke(r,RO0-3,RO1+3),up*el,side*AZ),-side*g)
    def run(ps):
        b=[pos(*p) for p in ps]; out.extend(Manifold.batch_hull([b[i],b[i+1]]) for i in range(len(b)-1))
    for a in range(2):
        for b in range(3):
            if b==2 or bits>>(a*2+b)&1: run([(e,COL[b]) for e in np.linspace(ROW[a],ROW[a+1],7)])
    for a in range(3):
        for b in range(2):
            if bits>>(4+a*2+b)&1: run([(ROW[a],g) for g in np.linspace(COL[b],COL[b+1]+(6 if b else 0),4 if b==0 else 8)])
    return join(out)
def inner(up):
    m=lune(RI1,RI0,0.3,W_IN)-spoke(7.5,20,60,48)
    m=join(m,stud(ROW[0],-AZ)^rod(60,100),stud(ROW[0],AZ))
    return m if up>0 else m.rotate((0,0,180))
def outer(bu,bd,side):
    m=lune(RO1,RO0,0.3,W_OUT).rotate((0,0,-90 if side>0 else 90))
    m=m-maze_cut(bu,1,side)-maze_cut(bd,-1,side)-spoke(8,20,60,48)
    fin=Manifold.batch_hull([at(spoke(1.7,RO0+.6,RP-1.2),0,side*11.5),at(spoke(1.7,RO0+.6,RP+.4),0,side*19)])
    return join(m,fin)
