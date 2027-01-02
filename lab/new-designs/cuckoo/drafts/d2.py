import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
up=lambda m:m.rotate([90,0,0])
def sc(parts): return [(up(m),c) for m,c in parts]
def kraken(h, ins):
    P=[]
    base=solid2(affinity.translate(rounded(150,20,6),0,-70),50,-15); P.append((base,"navy"))
    head=join(ball(34).scale([1,1.1,.8]).translate([0,-45,-12])); 
    eyes=join(ball(6).translate([-14,-35,14]),ball(6).translate([14,-35,14]))
    P+= [(head,"purple"),(eyes,"white"),(join(ball(3).translate([-14,-35,19]),ball(3).translate([14,-35,19])),"black")]
    sh=[rect2(-4,-50,4,60)]; teeth=[Polygon([(4,-10+8*k),(8,-3+8*k),(4,-3+8*k)]) for k in range(8)]
    fl=LineString([(-34,-28),(-26,-44),(0,-54),(26,-44),(34,-28)]).buffer(5)
    tip=[Polygon([(s*26,-30),(s*46,-26),(s*36,-10)]) for s in(-1,1)]
    ring=affinity.translate(disc2(11),0,68).difference(affinity.translate(disc2(6),0,68))
    a=solid2(sh+teeth+[fl,ring]+tip+[affinity.translate(rounded(44,7,3),0,46)],8,26).translate([0,h,0]); P.append((a,"yellow"))
    for i,(s,y) in enumerate([(-1,-5),(1,12),(-1,30),(1,-22)]):
        x=s*(20+22*(1-ins[i]))
        t=path2([(x+s*60,y-10),(x+s*35,y-4),(x+s*15,y+8),(x,y),(x+s*4,y-9),(x+s*12,y-6)],9)
        P.append((solid2(t,10,24),["red","teal","pink","orange"][i]))
    return sc(P)
pair("kraken.png",kraken(0,[1,1,1,1]),kraken(75,[0,0,0,0]),draft=True,tilt=12,yaw=-15)
def croc(a,out):
    P=[]
    low=Polygon([(-90,0),(70,0),(84,10),(80,20),(-30,20),(-50,32),(-90,30)]).buffer(-3).buffer(3)
    P.append((solid2(low,22),"green"))
    jaw=Polygon([(-50,30),(-30,24),(78,24),(86,34),(72,44),(-10,48),(-22,62),(-42,62),(-60,48)]).buffer(-3).buffer(3)
    teeth=[Polygon([(x-5,25),(x+5,25),(x,13)]) for x in range(0,78,15)]
    sect=Polygon([(-45,40)]+[(-45+(34 if k%2 else 40)*math.cos(math.radians(150+k*6)),40+(34 if k%2 else 40)*math.sin(math.radians(150+k*6))) for k in range(16)])
    rot=lambda m:m.translate([45,-40,0]).rotate([0,0,a]).translate([-45,40,0])
    P.append((rot(solid2(jaw,22)),"green")); P.append((rot(solid2(teeth,6,8)),"white")); P.append((rot(solid2(sect,6,22)),"yellow"))
    P.append((rot(ball(5).translate([-30,58,20])),"black"))
    bt=[Polygon([(x-5,19),(x+5,19),(x,30)]) for x in range(8,78,15)]
    P.append((solid2(bt,6,8),"white"))
    bx=(20,26) if not out else (100,40)
    bird=join(ball(8).translate([bx[0],bx[1],11]),ball(6).translate([bx[0]+7,bx[1]+8,11])); P.append((bird,"sky")); P.append((rod(2.5,8,24,.3).rotate([0,90,0]).translate([bx[0]+12,bx[1]+8,11]),"orange"))
    return sc(P)
pair("croc.png",croc(0,False),croc(32,True),draft=True,tilt=12,yaw=-15)
