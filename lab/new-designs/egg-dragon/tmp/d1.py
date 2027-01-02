import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
from geo import *
def groove(pts,s=4.8,depth=6):
    """cut for a slot along directions pts (unit vectors)"""
    c=[put(rod(s/2,depth+4,16).translate([0,0,R-depth]),[.3,.2,.9] if abs(p[2])<.9 else [1,0,0],p,[0,0,0]) for p in pts]
    return join([Manifold.batch_hull([c[i],c[i+1]]) for i in range(len(c)-1)])
def lat(l,a,b,n): return [sph(a+(b-a)*i/n,l) for i in range(n+1)]
def strand(a,b,l0,l1,n=16):
    f=lambda t:t*t*(3-2*t); return [sph(a+(b-a)*i/n,l0+(l1-l0)*f(i/n)) for i in range(n+1)]
# egg profile: round up to latitude 62, then a taller tip
prof=[(0,0)]+[(R*math.cos(math.radians(a)),R*math.sin(math.radians(a))) for a in range(0,91,3)]
prof=[(r,z if z<38 else 38+(z-38)*1.9) for r,z in prof]
top=revolve2(prof+[(0,0)][:0],128)
cut=groove(lat(50,0,360,72))
for a in (0,120,240): cut=cut+groove(strand(a,a+70,0,50))
top=(top-cut)-groove(lat(0,0,360,96)).translate([0,0,0])
low=revolve2([(0,0),(0,-R*.9)]+[(R*math.cos(math.radians(a)),R*math.sin(math.radians(a))) for a in range(-64,1,4)],128)
low=low-groove(lat(0,0,360,96))-rod(41,60,96).translate([0,0,-36])
foot=revolve2([(0,-50),(34,-50),(34,-46),(25,-41),(0,-41)],96)
low=low+foot
def pose(dirs): return dragon([R*unit(d) for d in dirs],[unit(d) for d in dirs])
s=[sph(-150+15*k,0) for k in range(16)]
start=[(top,"grey"),(low,"navy")]+pose(s)
gem=Manifold.sphere(20,8).rotate([0,0,10])
e=[sph(200-k*360/17,50) for k in range(16)][::-1]
up=lambda ps,m:[(a.transform(m),c) for a,c in ps]
T=np.c_[np.eye(3),[0,0,62.]]
win=[(low,"navy"),(gem.translate([0,0,-8]),"lime")]+up([(top-rod(41,30,96).translate([0,0,-1]),"grey")]+pose(e),T)
pair("tmp/d1.png",start,win,draft=True,tilt=22,yaw=-20)
