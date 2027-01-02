from d1 import *
def antler(h=1,tines=((.3,24,-70),(.52,26,-62),(.72,22,-55),(.88,16,-50))):
    t=np.linspace(0,1,30); ang=np.radians(75-95*t**1.1); st=72/29
    pts=np.r_[[[0,0]],np.cumsum(np.c_[np.cos(ang)*st,np.sin(ang)*st],axis=0)[:-1]]
    parts=[taper(pts,4.2,2.4)]
    for f,l,a in tines:
        i=int(f*29); d=ang[i]+math.radians(a); q=[pts[i]+np.array([math.cos(d+math.radians(k*18)),math.sin(d+math.radians(k*18))])*l*k for k in np.linspace(0,1,6)]
        parts.append(taper(q,3,1.8))
    g=unary_union(parts); return affinity.scale(g,1,h,origin=(0,0))
def stag(x,flip,c,th):
    face=Polygon([(8,-10),(8,10),(-6,13),(-22,9),(-44,6),(-50,0),(-44,-6),(-22,-9),(-6,-13)]).buffer(3,8)
    ears=[Polygon([(0,s*10),(-4,s*30),(-14,s*26),(-12,s*9)]).buffer(1.5) for s in(-1,1)]
    S=[(join(solid2(unary_union([face]+ears),9,8),solid2(face.buffer(-4),3,17)),"brown"),(join([ball(3).translate([-10,s*9,18]) for s in(-1,1)]+[solid2(Point(-48,0).buffer(4.5),3,17)]),"black")]
    for s in(-1,1):
        S.append((solid2(place(antler(s),4,s*8,s*th),6,10),c))
    if flip: S=[(m.rotate([0,0,180]),k) for m,k in S]
    return [(m.translate([x,0,0]),k) for m,k in S]
base=(solid2(rounded(230,40,20),7),"navy")
pair("s1.png",[base]+stag(-32,0,"orange",0)+stag(32,1,"teal",6),[base]+stag(-95,0,"orange",25)+stag(95,1,"teal",25),draft=True,tilt=62,yaw=-10)
# handcuffs: two rings with a swinging jaw, hooked through each other and a chain bar
def cuff(x,y,r,a,c,z=4):
    ring=Point(0,0).buffer(r,48).difference(Point(0,0).buffer(r-8,48)).difference(Polygon([(0,0),(80,-22),(80,22)]))
    jaw=Point(0,0).buffer(r,48).difference(Point(0,0).buffer(r-8,48)).intersection(Polygon([(0,0),(80,-22),(80,22)]))
    jaw=affinity.rotate(jaw,a,origin=(r*.9,-12))
    return [(solid2(ring,8,z).translate([x,y,0]),"silver"),(solid2(jaw,8,z).translate([x,y,0]),c)]
f=(solid2(rounded(200,90,20),4),"navy")
pair("h1.png",[f]+cuff(-22,0,36,0,"red")+[(a.rotate([0,0,180]).translate([0,0,9]),c) for a,c in cuff(-22,0,36,0,"blue")],[f]+cuff(-52,0,36,-70,"red")+[(a.rotate([0,0,180]),c) for a,c in cuff(-52,0,36,-70,"blue")],draft=True,tilt=50)
from PIL import Image
a,b=Image.open("s1.png"),Image.open("h1.png"); o=Image.new("RGB",(a.width,a.height*2+8)); o.paste(a,(0,0)); o.paste(b,(0,a.height+8)); o.save("sh.png")
