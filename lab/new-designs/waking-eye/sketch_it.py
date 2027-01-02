"""Waking Eye: true parts in mm and the pictures.  python3 sketch_it.py [draft]"""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import *
import numpy as np, math
N=160
RE,RI0,RI1,RO0,RO1,RC,RP=37.0,37.5,40.7,41.1,44.5,45.1,49.8      # eye, inner lids, outer lids, cavity, knob top
AZ=27.0; ROW=[10,31,56]; COL=[0,16,50]; PR,SR=3.2,3.6
W_IN,W_OUT=53,56; APER=56
s_,c_=lambda d:math.sin(math.radians(d)),lambda d:math.cos(math.radians(d))
def sph(r,n=N): return Manifold.sphere(r,n)
def lune(r1,r0,a,b):
    s=sph(r1)-sph(r0)
    return s.trim_by_plane((0,c_(a),-s_(a)),0).trim_by_plane((0,-c_(b),s_(b)),0)
def rx(m,d): return m.rotate((-d,0,0))       # + lifts the front edge toward +Y
def ry(m,d): return m.rotate((0,d,0))        # + swings toward +X
def spoke(r,r0,r1,n=24): return rod(r,r1-r0,n).translate([0,0,r0])
def at(m,el,az): return rx(ry(m,az),el)      # az about Y first, then elevation about X
def stud(el,az): return at(join(spoke(PR,RI0+.8,RP-1.4,40),rod(PR,1.4,40,1.9).translate([0,0,RP-1.4])),el,az)
def maze_cut(bits,up,side,r=SR):
    """slot swept by the knob of the upper (up=1) or lower (-1) lid, in the frame of the outer lid on side -1 (left) or 1"""
    out=[]
    def pos(el,g): return ry(at(spoke(r,RO0-3,RO1+3,28),up*el,side*AZ),-side*g)
    def run(ps):
        b=[pos(*p) for p in ps]; out.extend(Manifold.batch_hull([b[i],b[i+1]]) for i in range(len(b)-1))
    for a in range(2):
        for b in range(3):
            if b==2 or bits>>(a*2+b)&1: run([(e,COL[b]) for e in np.linspace(ROW[a],ROW[a+1],7)])
    for a in range(3):
        for b in range(2):
            if bits>>(4+a*2+b)&1: run([(ROW[a],g) for g in np.linspace(COL[b],COL[b+1]+(6 if b else 0),4 if b==0 else 8)])
    return join(out)
PEEP=solid2(affinity.scale(disc2(1),10.5,5.6),60,20)
def ears(m,r0,r1,first):
    """two thin ears at the +X and -X poles: one takes the inner half of the layer, the other the outer half"""
    zone=lambda r:join(rod(r,200).translate([0,0,-100]).rotate((0,90,0)))
    mid=(r0+r1)/2; shell=sph(r1)-sph(r0)
    m=m-zone(8.3)
    px=(sph(mid-.15)-sph(r0))^rod(7.6,80).rotate((0,90,0)); nx=(sph(r1)-sph(mid+.15))^rod(7.6,80).rotate((0,-90,0))
    # a short web joins each ear to its own lid
    web=(lune(r1,r0,0.3,90)^(zone(10)))
    wp=(web^(sph(mid-.15)-sph(r0))).trim_by_plane((1,0,0),0); wn=(web^(sph(r1)-sph(mid+.15))).trim_by_plane((-1,0,0),0)
    return join(m,px,nx,wp,wn)-zone(2.3)
def inner(up):
    m=ears(lune(RI1,RI0,0.25,W_IN),RI0,RI1,0)-PEEP
    m=join(m,stud(ROW[0],-AZ),stud(ROW[0],AZ))
    return m if up>0 else m.rotate((0,0,180))
def outer(bu,bd,side):
    m=ears(lune(RO1,RO0,0.25,W_OUT),RO0,RO1,0).rotate((0,0,-90 if side>0 else 90))
    m=m-maze_cut(bu,1,side)-maze_cut(bd,-1,side)-PEEP
    fin=Manifold.batch_hull([at(spoke(2.0,RO0+.6,RO1+1,20),0,side*14),at(spoke(2.0,RO0+.6,RP+1.6,20),0,side*17),at(spoke(2.0,RO0+.6,RP+1.6,20),0,side*22)])
    return join(m,fin)
def eyeball():
    ir=rod(23,60)
    iris=(sph(RE)^ir).trim_by_plane((0,0,1),5)
    slit=sph(RE+.3)^solid2(Polygon([(0,20.5),(2.2,11),(3.2,0),(2.2,-11),(0,-20.5),(-2.2,-11),(-3.2,0),(-2.2,11)]).buffer(1),60)
    ring=(sph(RE+.15)^(rod(23.3,60)-rod(20.8,70))).trim_by_plane((0,0,1),5)
    rays=sph(RE+.1)^join([solid2(Polygon([(5,-.1),(5,.1),(21,1.0),(21,-1.0)]),60).rotate((0,0,a)) for a in range(0,360,15)])
    rays=rays.trim_by_plane((0,0,1),5)
    return [(sph(RE).trim_by_plane((0,0,1),-22)-ir.translate([0,0,1]),"#f1dd9a"),(iris-slit,"yellow"),((ring+rays)-slit,"orange"),(slit,"black")]
RF=56.0
def leaf(w,l,t,lift=0):
    a=Manifold.sphere(1,20).scale((w/2,l*.42,t)); tip=Manifold.sphere(.9,12).translate([0,-l*.72,t*.55+lift]); return Manifold.batch_hull([a,tip])
def put(m,th,psi,r):   # th from the gaze, psi clockwise from up ; local -Y points away from the gaze
    return m.translate([0,0,r]).rotate((th,0,0)).rotate((0,0,180-psi))
def horn(points,radii):
    b=[Manifold.sphere(r,28).translate(list(p)) for p,r in zip(points,radii)]
    return join([Manifold.batch_hull([b[i],b[i+1]]) for i in range(len(b)-1)])
def notch(m):
    cuts=[]
    for s in (1,-1):
        for t in (1,-1):
            p=[at(spoke(PR+.7,RC-1,90,24),t*e,s*AZ) for e in (38,50,ROW[2]+.8)]
            cuts+= [Manifold.batch_hull([p[0],p[1]]),Manifold.batch_hull([p[1],p[2]])]
        p=[at(spoke(2.7,RC-1,90,24),0,s*a) for a in (38,60,COL[2]+23.5)]
        cuts+=[Manifold.batch_hull([p[0],p[1]]),Manifold.batch_hull([p[1],p[2]])]
    return m-join(cuts)
def bezel():
    r0=RC*s_(APER); 
    f=(sph(RF)-sph(RC)).trim_by_plane((0,0,1),0)-rod(r0,80,128,r0+0)
    lip=revolve2([(r0,RC*c_(APER)-1.5),(r0+6.5,RC*c_(APER)-3),(r0+7.5,RC*c_(APER)+5),(r0+4,RC*c_(APER)+9.5),(r0+1,RC*c_(APER)+8.0)],128)
    return f,(lip-sph(RC))

M=[int(x,16) for x in "179 18d 345 13b".split()]          # slots: left lid upper, lower half; right lid upper, lower half
TILT=66
def frame():
    f,lip=bezel(); S=[]
    for th,n,w,l,t,off in ((60,18,16,17,4.2,0),(77,20,18,20,5,.5),(96,20,20,22,5,0)):
        for k in range(n): S.append(put(leaf(w,l,t),th,360*(k+off)/n,RF-1.2))
    S=join(S)-sph(RC)-rod(RC*s_(APER)+6,90)
    bowl=(sph(RF)-sph(RC)).trim_by_plane((0,0,-1),0)
    hs=[]
    for a,q in ((-56,15),(-18,19),(0,23),(18,19),(56,15)):
        p=[(0,RF*.84,20),(0,RF+3,13),(0,RF+q*.6,3),(0,RF+q,-9),(0,RF+q*1.15,-22)]
        hs.append(horn(p,[9,8,5.8,3.2,.7]).rotate((0,0,-a)))
    return [(notch((f+S+bowl)-lip),"navy"),(notch(lip),"#5f7489"),(notch(join(hs)-sph(RC)),"grey")]
def foot(): return Manifold.batch_hull([rod(43,5,96).scale((1.2,1,1)).translate([0,16,-64]),sph(36,48).translate([0,10,-8])])-sph(RC+2)
def lids(m=M): return inner(1),inner(-1),outer(m[0],m[1],-1),outer(m[2],m[3],1)
def grip(el,az): return at(join(spoke(PR+.06,RO1-.5,RP-1.4,40),rod(PR+.06,1.45,40,1.95).translate([0,0,RP-1.4])),el,az)
def fingrip(side): return Manifold.batch_hull([at(spoke(2.06,RO1+.1,RO1+1.1,20),0,side*14),at(spoke(2.06,RO1+.1,RP+1.66,20),0,side*17),at(spoke(2.06,RO1+.1,RP+1.66,20),0,side*22)])
def place(P,u,d,l,r):
    U,D,L,R=P; k=join(grip(ROW[0],-AZ),grip(ROW[0],AZ)); k2=k.rotate((0,0,180))
    return [(rx(U,u),"teal"),(rx(D,-d),"teal"),(ry(L,-l),"red"),(ry(R,r),"red"),(rx(k,u),"#86e3cf"),(rx(k2,-d),"#86e3cf"),(ry(fingrip(-1),-l),"#f58a70"),(ry(fingrip(1),r),"#f58a70")]
def world(S): return [(m.rotate((TILT,0,0)),c) for m,c in S]
def arrow(pts,color="lime",r=1.5):
    """a flat arrow floating just above the outer lids, through (elevation, azimuth) points"""
    b=[at(Manifold.sphere(r,14).translate([0,0,RP+4]),e,a) for e,a in pts]; b=[Manifold.batch_hull([b[i],b[i+1]]) for i in range(len(b)-1)]
    (e0,a0),(e1,a1)=pts[-2],pts[-1]; n=math.hypot(e1-e0,a1-a0); de,da=(e1-e0)/n,(a1-a0)/n
    tip=at(Manifold.sphere(.5,12).translate([0,0,RP+4]),e1+6*de,a1+6*da); w=[at(Manifold.sphere(r*.7,12).translate([0,0,RP+4]),e1+s*4.5*da,a1-s*4.5*de) for s in (1,-1)]
    return (join(b+[Manifold.batch_hull([tip]+w)]),color)
if __name__=="__main__":
    dr="draft" in sys.argv; P=lids(); E=eyeball(); F=frame(); FT=[(foot(),"navy")]
    for n,m in zip("UDLR",P): print(n,"pieces",len(m.decompose()),"volume",round(m.volume()))
    full=lambda *s: world(E+place(P,*s)+F)+FT
    pair("tmp/d.png" if dr else "pair.png",full(0,0,0,0),full(46,46,50,50),tilt=20,yaw=-10,zoom=1.09,draft=dr)
    # how it works: the frame is cut away below its front lip so the lids can be seen
    cup=[((sph(RF-3)-sph(RC)).trim_by_plane((0,0,-1),4),"navy")]
    def X(e,a): p=at(Manifold.sphere(.1,8).translate([0,0,RP+4]),e,a); return at(join([box(13,2.6,2.6).rotate((0,0,q)).translate([0,0,RP+4]) for q in (45,-45)]),e,a),"black"
    def how(st,*extra): return world(E+place(P,*st)+cup+list(extra))
    film("tmp/h.png" if dr else "how.png",[how((0,0,0,0),arrow([(17,-24),(32,-24)]),arrow([(17,24),(32,24)])),
        how((0,0,0,0),arrow([(0,-24),(0,-50)],"black"),X(0,-37)),
        how((0,46,16,50),arrow([(-50,-20),(-36,-20)]),arrow([(-50,22),(-36,22)])),
        how((0,21,33,50),arrow([(0,-62),(0,-78)]))],tilt=20,yaw=-8,zoom=1.0,draft=dr,columns=2)
