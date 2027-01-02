import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
def taper(pts, r0, r1):
    n=len(pts); L=np.r_[0,np.cumsum(np.hypot(*np.diff(np.array(pts),axis=0).T))]; L/=L[-1]
    b=[Point(*p).buffer(r0+(r1-r0)*t,12) for p,t in zip(pts,L)]
    return unary_union([b[i].union(b[i+1]).convex_hull for i in range(n-1)])
def curl(p, R, rin, turns, h):
    s=np.linspace(0,1,50*int(math.ceil(turns)))
    a=math.pi/2-2*math.pi*turns*s; rho=R+(rin-R)*s
    sp=np.c_[p+rho*np.cos(a), rho*np.sin(a)]
    st=np.array([[0,0],[p*.25,R*.45],[p*.55,R*.9]])
    pts=np.r_[st,sp]; pts[:,1]*=h
    # smooth stalk
    from scipy.interpolate import splprep,splev
    return pts
def place(g,x,y,th): return affinity.translate(affinity.rotate(g,th,origin=(0,0)),x,y)
def ship(x,z=3):
    hull=Polygon([(-52,-11),(30,-12),(44,-8),(58,0),(44,8),(30,12),(-52,11)]).buffer(3,8).buffer(-1)
    h=solid2(hull,11)-solid2(hull.buffer(-3),6,7)
    m=join([rod(3.4,48).translate([a,0,2]) for a in(-38,2,40)])
    sails=[]
    for a,s in((-38,.85),(2,1.1),(40,.8)):
        pl=Polygon([(-15*s,0),(15*s,0),(12*s,24*s),(-12*s,24*s)]).buffer(1,4)
        q=solid2(pl,2.4,-1.2).rotate([90,0,0]).rotate([0,0,90]).translate([a+3,0,24]); sails.append(q)
    return [(h.translate([x,0,z]),"brown"),(m.translate([x,0,z]),"tan"),(join(sails).translate([x,0,z]),"yellow")]
def sea():
    o=rounded(200,130,30)
    return solid2(o,8)-box(210,31,20).translate([20,0,4])+box(200,31,4)
def head():
    b=ball(26).scale([1,1.1,.9]).translate([-98,0,18]); b=b^box(200,200,200)
    return [(b,"red")]+[(ball(6).translate([-80,s*11,30]),"white") for s in(-1,1)]+[(ball(3.4).translate([-75.5,s*11,32]),"black") for s in(-1,1)]
def scene(x,ths):
    S=[(sea(),"navy")]+head()+ship(x)
    for (px,py,h,th),c in zip(ths,("red","red","red")):
        g=taper(curl(46,20,6,1.4,h),5.5,2.6)
        S.append((solid2(place(g,px,py,th),7,16),c)); S.append((rod(6,26).translate([px,py,0]),"navy"))
    return S
if __name__=="__main__":
    a=scene(-30,[(-60,44,1,-75),(-28,-46,-1,75),(35,46,-1,-110)])
    b=scene(85,[(-60,44,1,60),(-28,-46,-1,-60),(35,46,-1,40)])
    pair("k1.png",a,b,draft=True,tilt=50,yaw=-25)
