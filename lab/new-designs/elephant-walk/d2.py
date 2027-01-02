from parts import *
# broken sword, three shards, chasm
def zig(x,s=1): return [(x-3,-20),(x-3,-3),(x+4,-3),(x+4,3),(x-3,3),(x-3,20)]
blade=Polygon([(-52,-8),(40,-8),(62,0),(40,8),(-52,8)])
hilt=unary_union([rect2(-58,-19,-51,19).buffer(1.5),rect2(-84,-5,-55,5).buffer(1.5),Point(-88,0).buffer(7.5)])
def left(x): return Polygon(zig(x)+[(-200,20),(-200,-20)])
a=blade.intersection(left(-20)); b=blade.intersection(left(18)).difference(left(-20).buffer(.35)); c=blade.difference(left(18).buffer(.35))
def part(g,x,y,col,h=8): return (solid2(g,h,.4).translate([x,y,0]),col)
full=rounded(230,150,10)
ch=rect2(28,-90,66,90)
land=solid2(full.difference(ch),12,-12); low=solid2(full,3,-13)
posts=[(rod(6,11).translate([x,y,0]),"grey") for x,y in [(-70,30),(-20,-18),(8,38),(-60,-45),(90,20),(90,-40)]]
rim=solid2(full.difference(rounded(220,140,7)),9,0)
T=[(land,"grey"),(low,"navy"),(rim,"grey")]+posts
start=T+[part(unary_union([a]),10,10,"silver"),part(hilt,10,10,"yellow"),part(b,-40,55,"silver"),part(c,-60,-58,"silver")]
win=T+[part(a,48,0,"silver"),part(hilt,48,0,"yellow"),part(b,48,0,"silver"),part(c,48,0,"silver")]
pair("d2.png",start,win,draft=True,tilt=58,yaw=8)
# fossil: dinosaur skull slab in four tiles
q=36
skull=Polygon([(-34,-4),(-35,12),(-28,24),(-12,29),(6,27),(22,20),(34,10),(36,0),(33,-5),(10,-4),(-4,-6),(-14,-4),(-20,-12),(-28,-14)]).buffer(-3).buffer(3.5)
jaw=Polygon([(-26,-14),(-18,-12),(-10,-12),(12,-10),(30,-10),(30,-16),(14,-21),(-8,-24),(-20,-22)]).buffer(-2).buffer(2.5)
eye=Point(-10,15).buffer(5); f2=Point(-24,10).buffer(4.5); f3=affinity.scale(Point(9,12).buffer(1),7,4); 
teeth=[Polygon([(x-2,-3),(x+2,-3),(x,-10.5)]) for x in range(0,33,5)]
art=unary_union([skull]+teeth).difference(unary_union([eye,f2,f3])).union(jaw)
sq=rounded(74,74,5)
quad=[rect2(-40,0,0,40),rect2(0,0,40,40),rect2(-40,-40,0,0),rect2(0,-40,40,0)]
def tab(x,y,h): return rect2(x-3,y-4,x+3,y+4) if h else rect2(x-4,y-3,x+4,y+3)
quad[0]=quad[0].union(tab(3,18,1)); quad[1]=quad[1].difference(tab(3,18,1).buffer(.3)).union(tab(18,-3,0)); quad[3]=quad[3].difference(tab(18,-3,0).buffer(.3)).difference(tab(3,-18,1).buffer(.3)); quad[2]=quad[2].union(tab(3,-18,1)).difference(tab(-18,-3,0).buffer(.3)); quad[0]=quad[0].union(tab(-18,-3,0))
def tile(i,x,y):
    base=sq.intersection(quad[i].buffer(-.15)); 
    return [(solid2(base,8).translate([x,y,0]),"tan"),(solid2(art.intersection(quad[i]).intersection(sq),2.5,8).translate([x,y,0]),"white")]
full=rounded(200,160,8); 
T=[(solid2(full,4,-4),"navy"),(solid2(full.difference(rounded(190,150,5)),9,0),"navy")]+[(rod(7,10).translate([x,y,0]),"navy") for x,y in [(-38,0),(0,38),(38,-38),(38,38),(-76,-38)]]
start=T+tile(0,-36,-20)+tile(1,38,35)+tile(2,70,38)+tile(3,-20,-35)
win=T+tile(0,0,-20)+tile(1,0,-20)+tile(2,0,-20)+tile(3,0,-20)
win=[w for w in win if True]
pair("d3.png",start,win,draft=True,tilt=62,yaw=8)
