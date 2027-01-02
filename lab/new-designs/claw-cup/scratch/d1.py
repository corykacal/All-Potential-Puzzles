import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
def sector(r0,r1,a0,a1,n=40):
    t=np.radians(np.linspace(a0,a1,n))
    return Polygon(np.r_[np.c_[r1*np.cos(t),r1*np.sin(t)],np.c_[r0*np.cos(t[::-1]),r0*np.sin(t[::-1])]])
def arc(r0,r1,a0,a1,round=2.5): return sector(r0,r1,a0,a1).buffer(-round,16).buffer(round,16)
# ---- turtle
def turtle(out, arcs, egg=None):
    sc=[]
    shell=rod(70,8,128)+ (rod(70,8,128,r2=66).translate([0,0,8]))
    for r in (31,49): shell-=solid2(disc2(r+6.5).difference(disc2(r-6.5)),10,8)
    lanes=[0,55,125,180,235,305]
    for a in lanes: shell-=(box(90,17,20).translate([55,0,3]).rotate([0,0,a]))
    sc.append((shell,"navy"))
    for k,a in enumerate(lanes):
        d=36*out[k]/2
        if k==0: # head
            b=solid2(unary_union([rect2(12,-8,70,8),affinity.scale(disc2(13),1.25,1).translate if False else affinity.translate(affinity.scale(disc2(13),1.25,1),66,0)]),9,3)
            b+=ball(13).scale([1.25,1,.75]).translate([66,0,9])
            sc+= [(ball(2.6).translate([75+d,s*7,15.5]).rotate([0,0,a]),"black") for s in (-1,1)]
        elif k==3: b=solid2(Polygon([(12,-8),(50,-8),(74,0),(50,8),(12,8)]).buffer(1),8,3)
        else: b=solid2(unary_union([rect2(12,-8,58,8),affinity.translate(affinity.scale(disc2(11),1.1,1),62,0)]),8,3)
        b+=box(9,9,8).translate([31,0,9])
        sc.append((b.translate([d,0,0]).rotate([0,0,a]),"lime"))
    for r,a0,a1 in arcs: sc.append((solid2(arc(r-6,r+6,a0,a1),9,11.5),"orange"))
    if egg is not None: sc.append((ball(15).translate([0,0,16+egg]),"yellow"))
    return sc
s=turtle([0]*6,[(49,-35,35),(49,80,150),(49,200,250),(31,15,45),(31,140,170)])
w=turtle([2]*6,[(49,10,45),(49,65,115),(49,195,225),(31,15,45),(31,140,170)])
pair("turtle.png",s,w,draft=True,tilt=52,yaw=-25)
# ---- cake
def cake(up, arcs):
    c=tube(52,30,46,128)+rod(52,6,128)+rod(70,4,128,r2=68).translate([0,0,-4])+rod(40,46)
    for z in (10,26): c-=tube(60,45,11).translate([0,0,z])
    sc=[]
    for k in range(6):
        a=k*60+20
        c-=box(10,10,60).translate([48,0,6]).rotate([0,0,a])
        h=36*up[k]
        cnd=rod(4.5,44,32).translate([47.5,0,2+h])
        sc.append((cnd.rotate([0,0,a]),"blue"))
        sc.append(((ball(4).scale([1,1,1.7]).translate([47.5,0,50+h])).rotate([0,0,a]),"yellow"))
    sc.append((c,"white"))
    for z,a0,a1 in arcs: sc.append((solid2(arc(46.5,57,a0,a1,1.5),10,z+.5),"pink"))
    return sc
pair("cake.png",cake([0]*6,[(10,200,300),(26,230,330),(10,320,370),(26,350,420)]),cake([1]*6,[(10,205,255),(26,265,310),(10,325,370),(26,325,370)]),draft=True,tilt=25)
# ---- egg
def egg(op,dragon):
    R=40; sc=[]
    prof=[(0,-46)]+[(38*math.cos(t)*(1-.12*math.sin(t)),46*math.sin(t)+ (8*math.sin(t) if t>0 else 0)) for t in np.radians(np.linspace(-80,89,60))]+[(0,54)]
    e=revolve2(prof); inner=revolve2([(r*.86,z*.86) for r,z in prof])
    sh=e-inner
    wedge=lambda a0,a1,z0,z1: solid2(sector(0,80,a0,a1),z1-z0,z0)
    hole=wedge(-130,-60,8,70)
    sc.append((sh-hole-wedge(-130,-60,-22,8),"navy"))
    door=sh^wedge(-128,-62,9,70); d2=sh^wedge(-128,-62,-21,7)
    k=1.07
    sc.append(((door.scale([k,k,k])).rotate([0,0,100 if op else 0]),"teal")); sc.append((d2.scale([k,k,1]).rotate([0,0,70 if op else 30]),"orange"))
    if dragon: pass
    hd=ball(15).scale([.9,1.2,.85]).translate([0,-20 if op else -8,18])+ball(9).scale([1,1.3,.7]).translate([0,-36 if op else -20,14])
    sc.append((hd,"green"))
    for s_ in(-1,1): sc.append((ball(3).translate([s_*8,-34 if op else -20,24]),"yellow"))
    sc.append((tube(34,24,14).translate([0,0,-54]),"navy"))
    return sc
pair("egg.png",egg(0,1),egg(1,1),draft=True,tilt=20,yaw=-10)
