import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
from PIL import Image, ImageDraw
def arc2(r0,r1,a0,a1,rnd=2):
    t=np.radians(np.linspace(a0,a1,60)); 
    p=Polygon(list(zip(r1*np.cos(t),r1*np.sin(t)))+list(zip(r0*np.cos(t[::-1]),r0*np.sin(t[::-1]))))
    return p.buffer(-rnd).buffer(rnd)
def rot(s,a): return affinity.rotate(s,a,origin=(0,0))
def at(s,x,y): return affinity.translate(s,x,y)
def draw(im,ox,oy,items,S=3):
    d=ImageDraw.Draw(im)
    for s,c in items:
        for g in ([s] if s.geom_type=="Polygon" else s.geoms):
            d.polygon([(ox+x*S,oy-y*S) for x,y in g.exterior.coords],fill=COLORS.get(c,c))
            for q in g.interiors: d.polygon([(ox+x*S,oy-y*S) for x,y in q.coords],fill="#3b4c5e")
head=unary_union([at(disc2(52),0,18),at(disc2(40),0,-22)]).buffer(6).buffer(-6)
# languages: eye shape at angle a (0 = lid/arch on top), mouth angle 0 = smile
def crescents(a,b,m):
    c=disc2(17)-at(disc2(17),0,-10); mo=disc2(30)-at(disc2(30),0,16)
    return [(at(rot(c,a),-24,24),"yellow"),(at(rot(c,b),24,24),"yellow"),(at(rot(mo,m),0,-22),"yellow")]
def lids(a,b,m):
    lid=disc2(18)&rect2(-30,0,30,30); mo=disc2(28)&rect2(-40,-40,40,-4)
    out=[]
    for x,r in((-24,a),(24,b)): out+=[(at(disc2(16),x,24),"white"),(at(rot(lid,r),x,24),"yellow"),(at(disc2(5),x,24),"black")]
    return out+[(at(rot(mo,m),0,-20),"red")]
def brows(a,b,m):
    br=arc2(13,21,35,145); mo=disc2(30)-at(disc2(30),0,16)
    out=[]
    for x,r in((-24,a),(24,b)): out+=[(at(disc2(12),x,22),"white"),(at(disc2(5),x,22),"black"),(at(rot(br,r),x,22),"yellow")]
    return out+[(at(rot(mo,m),0,-22),"red")]
moods={"happy":(0,0,0),"sad":(35,-35,180),"angry":(-35,35,180),"asleep":(180,180,0),"smug":(0,0,40)}
im=Image.new("RGB",(5*350,3*420),"white")
for j,f in enumerate((crescents,lids,brows)):
    for i,(k,v) in enumerate(moods.items()):
        draw(im,i*350+175,j*420+220,[(head,"navy")]+f(*v))
im.save("faces2d.png")
