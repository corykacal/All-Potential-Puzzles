from geo import *
from core import Kit
T=[l for l in open("h3.txt") if "ch=1" in l][8].split("|")[1]
P=[(tuple(c),frozenset(f)) for c,f in parse(T)]; w=Kit(C,S); til,keys=w.tilings(P); good=til[0]
ch=channel(); B,CA,d,ey=base()-ch,cap()-ch,dragon(),eyes()
SH=[(shard([(s+s0,i+i0) for s,i in keys[q][0]],ch),[(s+s0,i+i0) for s,i in keys[q][0]]) for m,q,s0,i0 in good]
def flat(part,cells,x,y,turn=0,lean=90):
    a=math.degrees(np.mean([(2*i-s)*W/2/R0 for s,i in cells]))
    p=part.rotate([0,0,-a-90]).rotate([-lean,0,0]).rotate([0,0,turn]); b=p.bounding_box()
    return p.translate([x-(b[0]+b[3])/2,y-(b[1]+b[4])/2,-b[2]])
TURN=205
def turned(q): return q.rotate([0,0,TURN])
pos=[(-64,-30,25),(-26,-62,-20),(24,-64,12),(66,-34,-25),(98,10,15),(-98,8,-10)]
def start(shc="blue",vc="white"):
    o=[(turned(B),vc),(turned(CA).translate([-56,58,-CA.bounding_box()[2]]),vc)]
    o+=[(flat(p,c,x,y,t),shc) for (p,c),(x,y,t) in zip(SH,pos)]
    g=lambda q:q.rotate([0,0,-65]).translate([58,62,-Z0+5])
    return o+[(g(d),"yellow"),(g(ey),"black")]
def win(shc="blue",vc="white"): return [(turned(q),c) for q,c in [(B,vc),(CA,vc),(d,"yellow"),(ey,"black")]+[(p,shc) for p,c in SH]]
if __name__=="__main__":
    film("t4.png",[start(),win(),start("blue","navy"),win("blue","navy")],draft=True,tilt=24,yaw=0,columns=2,zoom=1.08)
