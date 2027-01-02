"""Two cats, three turning parts each. True sizes in mm."""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import *
D=50.0; GAP=.5
# (curl side, radius, sweep in degrees, height of the tip, rise), (arm angle, reach, height of the paw)
A=((1,23,90,76,1.4),(90,33,66)); B=((-1,25,150,40,1.4),(90,22,72))
def hull(*b): return Manifold.batch_hull(list(b))
def ballat(r,x,y,z,n=28): return ball(r,n).translate([x,y,z])
def smooth(pts,k=6):
    """Catmull-Rom through the points, to make tails and arms look grown."""
    p=np.array(pts,float); p=np.vstack([2*p[0]-p[1],p,2*p[-1]-p[-2]]); o=[]
    for i in range(1,len(p)-2):
        for t in np.linspace(0,1,k,endpoint=False): o.append(.5*(2*p[i]+(p[i+1]-p[i-1])*t+(2*p[i-1]-5*p[i]+4*p[i+1]-p[i+2])*t*t+(3*p[i]-p[i-1]-3*p[i+1]+p[i+2])*t**3))
    return o+[p[-2]]
BORE=rod(3.4,200).translate([0,0,-5])
def heart_half(side):
    h=heart2(31); h=affinity.scale(h,1,.92); x0,y0,x1,y1=h.bounds; h=affinity.translate(h,-(x0+x1)/2,-y0)       # point at 0
    H=y1-y0; zig=[(0,-1),(0,5),(1.5,8.5),(-1.5,13.5),(1.5,18),(0,21),(0,H+1)]
    left=Polygon(zig+[(-40,H+1),(-40,-1)]).buffer(-GAP/2*1.2,join_style=2)
    half=h.intersection(left if side=='A' else affinity.scale(Polygon([( -x,y) for x,y in zig]+[(-40,H+1),(-40,-1)]),1,1).buffer(-GAP/2*1.2,join_style=2))
    half=half.buffer(-1).buffer(1) if half.buffer(-1).area>5 else half
    m=solid2(half,6.4,-3.2).rotate([90,0,0])           # lies in the x-z plane
    return m.translate([D/2,0,36.2])
def base(t):
    s,rad,span,ztip,pw=t; n=12
    m=revolve2([(0,0),(18.4,0),(20.4,1.6),(21,6),(21,11),(20.4,16),(19,21),(17.2,25.5),(15.6,29),(14.8,29.7),(0,29.7)])
    for y in(-8,8): m+=(hull(ballat(5.4,17,y,4.6),ballat(5,10,y*.9,8))^box(90,90,90))
    a=[(-13,0,7)]+[(rad*math.cos(math.pi+s*math.radians(span)*k/n),rad*math.sin(math.pi+s*math.radians(span)*k/n),6+(ztip-6)*(k/n)**pw) for k in range(n+1)]
    tl=sweep_tube(smooth(a,3),4.2,22)^box(200,200,200)
    return m-BORE, tl-BORE
def chest(p,side):
    phi,reach,zt=p; c,s=math.cos(math.radians(phi)),math.sin(math.radians(phi))
    m=revolve2([(0,30.3),(14.8,30.3),(15.5,31.2),(15.3,35),(14.2,43),(12.9,50),(11.4,56),(10.4,58.9),(0,58.9)])
    a=[(7*c,7*s,46),(reach*.72*c,reach*.72*s,44.5),(reach*c,reach*s,49),(reach*c,reach*s,zt)]
    arm=sweep_tube(smooth(a,6),3.9,22)
    hold=hull(ballat(3.6,9,0,48),ballat(3.2,15.5,0,48))
    return m-BORE, arm+hold-BORE
def head():
    m=hull(ball(15,64).scale([.98,1.04,.86]).translate([0,0,74]),rod(9,1).translate([0,0,62]))^box(80,80,60).translate([0,0,59.5])
    ears=Manifold()
    for s in(-1,1):
        ears+=hull(ballat(2.2,1,s*13,78),ballat(2.4,2.5,s*4.2,85),ballat(2.4,-5,s*8,80),ballat(1.3,0,s*12.6,96.5))
    for s in(-1,1): m+=ball(4.6,40).scale([1,1,.82]).translate([13.6,s*3.1,69.3])
    m+=ball(3.4).scale([1,1,.7]).translate([13,0,66.8])
    nose=hull(ballat(1.4,18.5,-1.6,72.6),ballat(1.4,18.5,1.6,72.6),ballat(1.2,18.2,0,70.9),ballat(1.1,23.5,0,72.2),ballat(1,18.5,0,73))
    eyes=Manifold(); pup=Manifold()
    for s in(-1,1):
        e=ball(4.1,40).scale([.45,1,1.12]).rotate([0,-10,s*24]).translate([12.4,s*6,77.6]); eyes+=e
        pup+=ball(3.3,32).scale([.42,.42,1.05]).rotate([0,-10,s*24]).translate([13.5,s*6.2,77.6])
    return m+ears-BORE.translate([0,0,0])^box(60,60,200), nose, eyes, pup
def stand():
    s=solid2(Point(-D/2,0).buffer(27,64).union(Point(D/2,0).buffer(27,64)).convex_hull,7)
    return s
COL=dict(A=("navy","#2f3e4e","yellow"),B=("orange","#e06f20","yellow"))
def cat(side,hd,ch,bs):
    t,p=A if side=='A' else B; c1,c2,ec=COL[side]; fl=0 if side=='A' else 180; x=-D/2 if side=='A' else D/2; P=[]
    def put(m,a,c): P.append((m.rotate([0,0,a*45+fl]).translate([x,0,7.4]),c))
    b,tl=base(t); k,arm=chest(p,side); put(b+tl,bs,c1); put(k+arm,ch,c2); put(heart_half(side),ch,"red")
    m,nose,eyes,pup=head(); put(m,hd,c1); put(nose,hd,"pink"); put(eyes,hd,ec); put(pup,hd,"black")
    return P
def scene(st): return [(stand(),"grey")]+cat('A',*st[:3])+cat('B',*st[3:])
START=(0,3,4,0,7,7); WIN=(0,)*6
if __name__=="__main__":
    a=sys.argv; pair("draft/p.png",scene(START),scene(WIN),draft=True,tilt=float(a[1]),yaw=float(a[2]))
