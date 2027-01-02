import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
C0=13.0                                    # centre of the meridian circle sits this far behind the axis
def P(rho,phi): a=math.radians(phi); return (rho*math.cos(a)-C0, rho*math.sin(a))
def band(r0,r1,f0,f1,n=30,deg=360):
    t=np.linspace(f0,f1,n); pts=[P(r1,f) for f in t]+[P(r0,f) for f in t[::-1]]
    pts=[(max(x,0),y) for x,y in pts]
    poly=Polygon(pts).buffer(0)
    cs=CrossSection([np.array(poly.normalize().exterior.coords)[:-1][::-1]]); return Manifold.revolve(cs,128,deg)
def loft(rows):                            # rows: (phi, rho0, rho1, w0, w1) hulls of cross sections
    def sec(f,a,b,w0,w1):
        x0,z0=P(a,f);x1,z1=P(b,f); return [(x0,-w0/2,z0),(x0,w0/2,z0),(x1,-w1/2,z1),(x1,w1/2,z1)]
    return join([Manifold.hull_points(np.array(sec(*rows[i])+sec(*rows[i+1]))) for i in range(len(rows)-1)])
ROW=[-9.0,8.5,26.0,43.5]; PITCH=17.5; RIM=19
W=13.0
def claw(kind):                            # kind 0: teeth in cells 1 and 3, kind 1: teeth in cells 0 and 2
    lo=-17; tip=53.5
    st=[(f,53.2,57.0,W+3,W+3) for f in np.linspace(lo,RIM+2,14)]
    a=loft(st)
    up=[(f,53.2,59.5-3*max(0,(f-RIM-10)/25),W*max(.06,1-((max(f,34)-34)/(tip-34))**1.6),W*.8*max(.05,1-((max(f,34)-34)/(tip-34))**1.6)) for f in np.linspace(RIM+1,tip,16)]
    a+=loft(up)
    for c in ((1,3) if kind==0 else (0,2)):
        f=ROW[c]; w=W if c<3 else 7
        a+=loft([(g,54,65 if c<3 else 62,w,w-1.5) for g in np.linspace(f-5.6,f+5.6,5)])
    return a
def turn(m,p,a): return m.translate([C0,0,0]).rotate([0,PITCH*p,0]).translate([-C0,0,0]).rotate([0,0,a])
def arcpiece(k,a0,a1,g=.5):
    f=ROW[k]; return band(57.6,66,f-5.9,f+5.9,8,a1-a0).rotate([0,0,a0])
def body():
    b=band(50,63,-56,RIM,60)
    for k in (0,1): b-=band(57.3,70,ROW[k]-6.3,ROW[k]+6.3,10)
    slot=loft([(f,52.9,57.4,W+3.8,W+3.8) for f in np.linspace(-70,RIM+4,20)])+loft([(f,54,70,W+.8,W+.8) for f in np.linspace(-70,RIM+4,20)])
    for i in range(5): b-=slot.rotate([0,0,72*i])
    return b
def nest():
    n=rod(46,26,128,r2=52).translate([0,0,-52])-band(0,67,-80,RIM,40)-rod(40,60).translate([0,0,-46])
    return n
def cap():
    c=band(50,52.8,RIM+.5,76.3,40)
    return c
def crack(): # jagged eye window in direction a
    return solid2(Polygon([(-9,-3),(-5,3),(-1,1.5),(2,6),(5,2),(10,3),(7,-2),(3,-3),(0,-6),(-4,-4)]),60)
def dragon(s=1):
    g=[]
    neck=sweep_tube([(0,0,-10),(-3,0,6),(-5,0,18),(-2,0,28)],8.5)
    head=Manifold.batch_hull([ball(9).translate([-3,0,31]),ball(6).translate([9,0,28]),ball(4.5).translate([14,0,27])])
    jaw=Manifold.batch_hull([ball(5).translate([0,0,26]),ball(3.5).translate([12,0,24])])
    horns=join([Manifold.batch_hull([ball(2.6).translate([-7,s_*5,36]),ball(.7).translate([-17,s_*8,43])]) for s_ in (-1,1)])
    w=[]
    for s_ in (-1,1):
        q=Polygon([(0,0),(6,16),(-2,26),(-5,17),(-10,19),(-12,10),(-18,9),(-14,0)])
        m=solid2(q.buffer(.6),2).rotate([90,0,90 if 0 else 0])
        w.append(m.translate([-4,0,4]).rotate([0,0,s_*35+180 if s_<0 else 35]).translate([-4,s_*9,2]))
    g.append((neck+head+jaw+join(w),"green")); g.append((horns,"white"))
    belly=ball(22).scale([1,1,.8]).translate([-2,0,0]); g.append((belly,"green"))
    for s_ in (-1,1):
        g.append((ball(3.0).translate([5,s_*6.2,33.2]),"yellow")); g.append((ball(1.5).translate([6.6,s_*8.2,33.8]),"black"))
    return g
def scene(p,arcs,kinds,open_=False,face=-60,capat=(95,-30,-10)):
    sc=[(body(),"navy"),(nest(),"navy")]
    for i in range(5): sc.append((turn(claw(kinds[i]),p[i],72*i),"yellow"))
    for k,a0,a1 in arcs: sc.append((arcpiece(k,a0,a1),"red"))
    cp=cap(); cr=crack().rotate([90,0,90]).translate([0,0,33]).rotate([0,0,face]); cp=cp-cr
    if open_: cp=cp.translate([0,0,-P(50,RIM)[1]]).rotate([0,0,0]).translate([capat[0],capat[1],-52])
    sc.append((cp,"white"))
    for m,c in dragon(): sc.append((m.rotate([0,0,face]),c))
    return sc
if __name__=="__main__":
    kinds=[0,0,0,1,1]
    s=scene([0]*5,[(0,-20,190),(0,205,259),(1,200,302)],kinds)
    w=scene([2]*5,[(0,-20,190),(0,225,279),(1,200,302)],kinds,True)
    pair("egg1.png",s,w,draft=True,tilt=24,yaw=0)
