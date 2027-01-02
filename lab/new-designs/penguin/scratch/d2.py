from d1 import *
C=18
def blk(x,y,w,h,c,D=26):   # cells from lower left
    return (solid2(rounded(w*C-.8,h*C-.8,3),D,6).translate([(x+w/2)*C,(y+h/2)*C,0]),c)
def hut(lift,pieces,leg):
    W,Hh=6,5; X=W*C; Y=Hh*C
    o=Polygon([(-6,-6),(X+6,-6),(X+6,Y+4),(X+16,Y+2),(X/2,Y+52),(-16,Y+2),(-6,Y+4)]).buffer(2)
    b=solid2(o,30)-solid2(rect2(0,0,X,Y),30,5)
    for lx in(1,4): b=b-solid2(rect2(lx*C,-20,(lx+1)*C,2),30,5)
    chim=solid2(rect2(X*.72,Y+20,X*.72+14,Y+50),26,2)
    roof=solid2(Polygon([(-14,Y+3),(X+14,Y+3),(X/2,Y+50)]).buffer(2),3,29)
    wn=solid2(disc2(10),3,31).translate([X/2,Y+20,0])
    s=[(b,"navy"),(chim,"grey"),(roof,"grey"),(wn,"navy")]
    for lx in(1,4):
        l=solid2(rounded(C-1,3*C-.8,3),24,6).translate([(lx+.5)*C,(leg+1.5)*C,0])+solid2(rounded(9,26,3),16,9).translate([(lx+.5)*C,leg*C-10,0])
        foot=join([solid2(path2([(0,0),(dx,-9)],6),22,8) for dx in(-15,-5,5,15)]).translate([(lx+.5)*C,leg*C-20,0])
        s+= [(l,"yellow"),(foot,"orange")]
    s+=[blk(*p) for p in pieces]
    return [(up(a).translate([0,0,lift]),c) for a,c in s]
a=hut(30,[(0,0,3,1,"sky"),(3,0,3,1,"sky"),(0,1,1,2,"sky"),(2,1,2,2,"sky"),(5,1,1,2,"sky"),(2,3,2,1,"sky"),(5,3,1,2,"sky")],1)
# legs moved down by two cells
b=hut(30+36+0,[(0,3,3,1,"sky"),(3,3,3,1,"sky"),(0,1,1,2,"sky"),(2,0,2,2,"sky"),(5,0,1,2,"sky"),(2,2,2,1,"sky"),(0,4,2,1,"sky")],-1)
pair("d2_hut.png",a,b,draft=True,tilt=14,yaw=-20)
def ship(angs):
    hull=Polygon([(-95,22),(-80,-14),(75,-14),(100,30),(80,22)]).buffer(3)
    s=[(solid2(hull,34,-17),"brown"),(solid2(rect2(-88,18,84,23),38,-19),"tan")]
    for i,a in enumerate(angs):
        L=[88,104,98,80][i]; x=-60+i*42; z=(-9,2)[i%2]
        m=solid2(path2([(0,0),(0,L)],6),6,z)
        sail=solid2(Polygon([(-17,24),(17,24),(14,54),(-14,54)]).buffer(2),3,z+4)+solid2(Polygon([(-14,58),(14,58),(10,L-8),(-10,L-8)]).buffer(2),3,z+4)
        s+=[(m.rotate([0,0,-a]).translate([x,20,0]),"navy"),(sail.rotate([0,0,-a]).translate([x,20,0]),["white","red","white","red"][i])]
    return [(up(p),c) for p,c in s]
pair("d3_ship.png",ship([70,-62,75,-40]),ship([0,0,0,0]),draft=True,tilt=16,yaw=-18)
