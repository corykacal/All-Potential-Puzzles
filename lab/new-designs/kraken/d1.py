from parts import *
def tent(cx,cy,R,a0,a1,arch=None,w=10,h=8):
    # head at a1: raised curl
    L=abs(a1-a0)*math.pi/180*R
    def wf(s,L): return w*(1-.55*smooth((s-L*.45)/(L*.55)))
    def hf(s,L): return h*(1-.5*smooth((s-L*.5)/(L*.5)))
    def zf(s,L): return 0
    body=sweep_arc(R,a0,a1,wf,hf,zf)
    # curl at the head: spiral rising
    a=math.radians(a1); d=1 if a1>a0 else -1
    pts=[];
    for k in range(0,26):
        t=k/25; ang=math.radians(200)*t; rr=7*(1-.55*t)
        # local frame: forward tangent f, up z
        fx,fy=-math.sin(a)*d,math.cos(a)*d
        c=(R*math.cos(a),R*math.sin(a))
        x=8*math.sin(ang)*(1-.3*t); z=4+10*(1-math.cos(ang))*.75
        pts.append((c[0]+fx*x,c[1]+fy*x,z,4.6*(1-.45*t)))
    curl=join([Manifold.batch_hull([ball(p[3],20).translate(p[:3]),ball(q[3],20).translate(q[:3])]) for p,q in zip(pts,pts[1:])])
    return (body+curl).translate([cx,cy,0])
def ship(L=46,B=15):
    t=np.linspace(0,1,24)
    half=[(-L/2+L*u, B/2*min(1,(1-u**3.2))*(.82+.18*min(1,u*3))) for u in t]
    o=Polygon(half+[(x,-y) for x,y in half[::-1]])
    lo=affinity.scale(o,.86,.62)
    hull=Manifold.hull_points(np.array([(x,y,0) for x,y in lo.exterior.coords]+[(x,y,9) for x,y in o.exterior.coords]))
    hull+=solid2(affinity.scale(o,1,1),2,9)-solid2(o.buffer(-1.6),3,9.6)
    stern=solid2(o.intersection(rect2(-L/2,-B,-L/2+11,B)),6,9)
    hull+=stern
    sail=Manifold(); mast=Manifold()
    for x,hh,ww in((-7,30,19),(9,25,16)):
        mast+=rod(1.3,hh+6,16).translate([x,0,8])
        # curved sail
        arc=[(x+2.5+4*math.cos(q)-2.0, ww/2*math.sin(q)/math.sin(1.1)) for q in np.linspace(-1.1,1.1,12)]
        sail+=solid2(LineString(arc).buffer(.9),hh*.72,15,top=.9) if False else solid2(LineString(arc).buffer(.9),hh*.72,15)
    return hull,sail+mast
def sea(rings,Rb=104,w=10.8,chan=True,y0=18):
    s=rod(Rb,10,160).translate([0,0,-10])
    for cx,cy,R in rings: s-=tube(R+w/2,R-w/2,4,120).translate([cx,cy,-3])
    if chan: s-=solid2(rect2(-7.5,-Rb-5,7.5,y0),4,-3)
    return s
def octohead(r=20):
    h=ball(r,64).scale([1,1,1.15]).translate([0,0,r*.55]); h=h.trim_by_plane([0,0,1],0)
    eyes=Manifold();pup=Manifold()
    for sx in(-1,1):
        eyes+=ball(5.2,32).translate([sx*9,-r*.8,r*.55]); pup+=ball(3,32).scale([.7,1,1.3]).translate([sx*9.3,-r*.8-4,r*.56])
    return h,eyes,pup
if __name__=="__main__":
    rings=[(-34,20,38),(36,14,38),(-30,-38,40),(32,-44,38)]
    s=sea(rings)
    def scene(angs,shipat):
        out=[(s,"navy")]
        for (cx,cy,R),(a0,a1) in zip(rings,angs): out.append((tent(cx,cy,R,a0,a1),"red"))
        h,e,p=octohead(19); 
        for m,c in((h,"red"),(e,"white"),(p,"black")): out.append((m.translate([0,66,0]),c))
        hu,sa=ship()
        hu,sa=[m.rotate([0,0,-90]).translate([0,shipat,-1]) for m in(hu,sa)]
        return out+[(hu,"yellow"),(sa,"white")]
    st=scene([(-120,20),(290,150),(150,-10),(250,110)],-4)
    wi=scene([(60,200),(-100,40),(110,250),(-80,60)],-125)
    pair("d1.png",st,wi,draft=True,tilt=42,yaw=-20)
