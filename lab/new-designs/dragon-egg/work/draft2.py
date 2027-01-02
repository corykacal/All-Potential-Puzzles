from parts0 import *
# cat in a box
def T(s,x,y,a): return place(s,(x,y,a))
body=smooth(rect2(-22,-34,22,34).buffer(4),4)
head=smooth(unary_union([rect2(-20,0,20,34).buffer(2),Polygon([(-22,26),(-20,50),(-4,34)]),Polygon([(22,26),(20,50),(4,34)])]),1.5)
legb=smooth(unary_union([cap([(0,0,9),(44,0,9)])]),1)
tail=smooth(cap([(0,0,8),(46,0,7)]),1); 
def box_():
    o=rounded(150,120,6); i=rounded(138,108,3)
    return join(solid2(o,3,0),plate(o.difference(i),0,18))
def cat(P,z=3.5):
    out=[]
    for s,p,c in P: out.append((plate(place(s,p),z,12),c))
    return out
def face(x,y,a,z=15.4):
    o=[]
    for dx in (-9,9):
        q=chain_pose((x,y,a),(dx,19),0); o+= [(rod(3.2,1).translate([q[0],q[1],z]),"lime"),(rod(1.4,1.5).translate([q[0],q[1],z]),"black")]
    q=chain_pose((x,y,a),(0,11),0); o.append((rod(2,1.2,3).translate([q[0],q[1],z]),"pink")); return o
st=[(box_(),"tan")]+cat([(body,(0,10,0),"orange"),(head,(0,48,12),"orange"),(legb,(-18,38,150),"orange"),(legb,(18,38,20),"orange"),(legb,(-18,-18,215),"orange"),(legb,(18,-18,-35),"orange"),(tail,(0,-26,-100),"orange"),(tail,(-8,-72,-150),"orange")])+face(0,48,12)
wi=[(box_(),"tan")]+cat([(body,(18,0,90),"orange"),(head,(-22,-2,90),"orange"),(legb,(-16,34,0),"orange"),(legb,(-16,-35,0),"orange"),(legb,(42,34,-12),"orange"),(legb,(42,-35,12),"orange"),(tail,(58,20,-90),"orange")])+face(-22,-2,90)
pair("d2.png",st,wi,draft=True,tilt=58,yaw=-12)
# skeleton in a coffin
bone=lambda L,r=4:smooth(unary_union([cap([(0,0,r),(L,0,r)]),Point(0,3.5).buffer(5),Point(0,-3.5).buffer(5),Point(L,3.5).buffer(5),Point(L,-3.5).buffer(5)]),1)
skull=smooth(unary_union([Point(0,20).buffer(17),rounded(18,16,3).buffer(0) and affinity.translate(rounded(20,16,3),0,4)]),2)
ribs=unary_union([rounded(7,62,3)]+[affinity.translate(rounded(44-3*abs(k-1)*2,6,3),0,20-11*k) for k in range(4)]+[affinity.translate(rounded(34,12,5),0,-30)])
cof=Polygon([(-26,100),(26,100),(52,50),(30,-95),(-30,-95),(-52,50)]); o=cof.buffer(7,join_style=1)
base=join(solid2(o,3,0),plate(o.difference(cof),0,16)); lid=plate(o,0,7)
cross=plate(unary_union([rounded(8,90,2),affinity.translate(rounded(44,8,2),0,18)]),6.9,2,1)
def sk(P): return cat(P)+[(rod(4,1).translate([*chain_pose(P[0][1],(d,20),0)[:2],15.2]),"black") for d in(-7,7)]
st=[(base,"navy"),(lid.translate([-140,0,0]),"navy"),(cross.translate([-140,0,0]),"grey")]+sk([(skull,(0,45,-20),"white"),(ribs,(0,10,0),"white"),(bone(36),(22,30,35),"white"),(bone(36),(52,50,70),"white"),(bone(36),(-22,30,160),"white"),(bone(36),(-55,42,110),"white"),(bone(44),(12,-24,-20),"white"),(bone(44),(54,-40,-80),"white"),(bone(44),(-12,-24,-110),"white"),(bone(44),(-27,-66,-60),"white")])
wi=[(base,"navy"),(lid.translate([0,0,16]),"navy"),(cross.translate([0,0,16]),"grey")]
pair("d3.png",st,wi,draft=True,tilt=58,yaw=-12)
