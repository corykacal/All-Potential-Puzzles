import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
up=lambda s:s.rotate([90,0,0])   # extrude along y; x stays, y->z
C=12;W=9;T=7
def flame(w,h):
    W2=w/2
    return Polygon([(-W2*.75,0),(W2*.75,0),(W2,h*.18),(W2*.98,h*.38),(W2*.62,h*.62),(W2*.5,h*.80),(W2*.12,h*.62),(-W2*.05,h),(-W2*.5,h*.72),(-W2*.72,h*.50),(-W2,h*.34),(-W2*.98,h*.16)]).buffer(1.2).buffer(-1.2)
R=["###...###","..#....#.","..#..#...","...#..#..",".#....#..","##...####","........."]
cells=[rect2(-W*C/2+c*C,(T-1-i)*C,-W*C/2+(c+1)*C,(T-i)*C) for i,r in enumerate(R) for c,ch in enumerate(r) if ch=="#"]
rocks=unary_union(cells).buffer(-3).buffer(5).buffer(-2.4,join_style=1)
B=-92
mount=Polygon([(-105,B),(105,B),(98,B+22),(82,-40),(74,-12),(66,30),(61,70),(60,T*C+1),(54,T*C+1),(54,-7),(-54,-7),(-54,T*C+1),(-59,T*C+1),(-62,62),(-70,25),(-76,-20),(-88,-48),(-99,B+26)]).buffer(-2).buffer(2)
back=Polygon([(-103,B),(103,B),(80,-42),(60,70),(58,T*C-4),(-58,T*C-4),(-62,55),(-80,-45)])
slot=path2([(0,B+14),(0,B+14+T*C)],7)
def scene(h,xs,order=((12,13,"yellow"),(12,25,"orange"),(12,13,"red"))):
    s=[(up(solid2(back,3)).translate([0,14,0]),"navy"),(up(solid2(unary_union([mount.difference(slot)]),9)),"grey"),(up(solid2(rocks,9)),"grey")]
    lava=rect2(-53.5,h*C-90,53.5,h*C-.8)
    s.append((up(solid2(lava,5)).translate([0,6,0]),"#e8571c"))
    s.append((up(solid2(disc2(8),9)).translate([0,0,B+14+h*C]).translate([0,-4,0]),"#e8571c"))
    for x,(w,hh,c) in zip(xs,order):
        f=solid2(flame(11.4,hh-1.5),12); X=-W*C/2+(x+.5)*C
        s.append((up(f).translate([X,-1,h*C]),c))
        for e in (-2.1,2.1): s.append((up(solid2(disc2(1.25),1)).translate([X+e,-13,h*C+4.6]),"black"))
    return s
if __name__=="__main__": pair("work/d1.png",scene(0,(2,3,4)),scene(7,(2,4,6)),draft=True,tilt=14,yaw=-16)
