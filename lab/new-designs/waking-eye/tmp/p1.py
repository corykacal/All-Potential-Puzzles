from geo import *
def eye():
    iris=(sph(RE+.01)^rod(23,60)).trim_by_plane((0,0,1),5)
    slit=sph(RE+.35)^solid2(Polygon([(0,20),(3.6,10),(5,0),(3.6,-10),(0,-20),(-3.6,-10),(-5,0),(-3.6,10)]).buffer(1),60)
    ring=(sph(RE+.2)^(rod(23.4,60)-rod(21.6,70))).trim_by_plane((0,0,1),5)
    return [(sph(RE)-rod(23,60),"#f4e3a8"),(iris-slit,"yellow"),(ring-slit,"orange"),(slit,"black")]
def frame():
    f=rod(62,20,96).translate([0,0,0])+rod(62,14,96,50).translate([0,0,20]); f=f-sph(RC)-rod(RC*math.sin(math.radians(54)),80)
    return [(f,"navy")]
M=(0x369,0x2c3,0x179,0x19d)
U,D=inner(1),inner(-1); L,R=outer(M[0],M[1],-1),outer(M[2],M[3],1)
for m in (L,R): print("lid pieces",[round(x.volume()) for x in m.decompose()])
E0,F=eye(),frame()
def scene(u,d,l,r,cov=True):
    P=E0+[(rx(U,u),"teal"),(rx(D,-d),"teal"),(ry(L,-l),"red"),(ry(R,r),"red")]+(F if cov else [])
    return [(m.rotate((62,0,0)),c) for m,c in P]
if __name__=="__main__":
    film("p1.png",[scene(0,0,0,0),scene(46,46,50,50),scene(21,0,16,0)],draft=True,tilt=22,yaw=-12,zoom=1.15)
