from d1 import *
# B: octopus sits on a pot as its lid, arms are curved bolts that turn under hoops on the rim
def potscene(open_):
    pot=revolve2([(0,0),(44,0),(58,30),(60,52),(46,52),(46,40),(40,8),(0,8)])
    out=[(pot,"navy")]
    for k in range(6):
        a=60*k+30
        h=(box(8,16,14)-box(20,9,10.5)).rotate([0,0,90]).rotate([0,0,0]).translate([0,53,51]).rotate([0,0,a]); out.append((h,"navy"))
    lid=rod(44,6).translate([0,0,46]); hd,e,p=octohead(26)
    oc=[(lid,"red"),(hd.translate([0,0,50]),"red"),(e.translate([0,-5,55]),"white"),(p.translate([0,-5.4,55]),"black")]
    for k in range(6):
        a=60*k
        t=tent(0,0,30,(30 if not open_ else -40)-20,(30 if not open_ else -40)+105).rotate([0,0,0]).translate([26,0,52]).rotate([0,0,a]); oc.append((t,"red"))
    if open_:
        oc=[(m.translate([150,0,-46]),c) for m,c in oc]; out.append((ball(24).translate([0,0,36]),"yellow"))
    return out+oc
pair("d2.png",potscene(False),potscene(True),draft=True,tilt=38,yaw=-20)
# C: turtle caught in broken rings
def turtle():
    shell=ball(20).scale([1,1.2,.55]).trim_by_plane([0,0,1],0)
    skin=ball(8).scale([.9,1.1,.8]).translate([0,28,3])
    for sx,sy,r in((-1,14,35),(1,14,-35),(-1,-16,-30),(1,-16,30)): skin+=ball(11).scale([1,.45,.35]).rotate([0,0,-sx*25]).translate([sx*23,sy,2])
    return shell,skin
def turt(open_):
    b=solid2(rounded(190,150,40),8,-8); out=[(b,"sky")]
    sh,sk=turtle(); d=[(-52,0,38),(0,38,40),(52,0,38),(0,-38,40)]
    for i,(x,y,R) in enumerate(d):
        a=[40,-60,200,120][i]+(0 if not open_ else [130,90,120,80][i])
        out.append((sweep_arc(R,a,a+250,lambda s,L:7,lambda s,L:6,lambda s,L:0).translate([x,y,0]),"orange"))
    off=[0,0,0] if not open_ else [0,120,-6]
    return out+[(sh.translate(off),"green"),(sk.translate(off),"lime")]
pair("d3.png",turt(False),turt(True),draft=True,tilt=45,yaw=-15)
