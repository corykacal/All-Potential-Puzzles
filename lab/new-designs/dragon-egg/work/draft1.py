from parts0 import *
W,U,D=58,82,62
inner=egg(W,U,D); outer=inner.buffer(8,32)
# zigzag crack
zz=[(-90,6)]+[(x,6+(7 if k%2 else -7)) for k,x in enumerate(np.linspace(-66,66,10))]+[(90,6)]
low=Polygon(zz+[(90,-120),(-90,-120)]); hi=Polygon(zz+[(90,140),(-90,140)])
def shell(part,T):
    o=outer.intersection(part); rim=o.difference(inner)
    s=join(plate(rim,0,16),solid2(o,3,0)); return s.transform(T)
def xf(dx,dy,a):
    c,s=math.cos(math.radians(a)),math.sin(math.radians(a))
    return np.array([[c,-s,0,dx],[s,c,0,dy],[0,0,1,0]])
def about(p,a):
    c,s=math.cos(math.radians(a)),math.sin(math.radians(a)); return np.array([[c,-s,0,p[0]-c*p[0]+s*p[1]],[s,c,0,p[1]-s*p[0]-c*p[1]],[0,0,1,0]])
body=smooth(unary_union([cap([(0,0,19),(40,0,16)])]))
neck=cap([(0,0,10),(36,0,9)])
head=smooth(unary_union([cap([(0,0,9),(14,0,12),(36,-1,7)]),Polygon([(2,6),(-10,19),(14,10)])]),1.2)
tail1=cap([(0,0,11),(40,0,8)]); tail2=smooth(unary_union([cap([(0,0,8),(36,0,4.5)]),Polygon([(30,0),(34,13),(56,0),(34,-13)])]),1.2)
leg=smooth(unary_union([cap([(0,0,10),(20,0,8)]),cap([(22,0,7),(30,10,6)])]),2)
wing=smooth(Polygon([(-7,-7),(-7,7),(10,14),(56,4),(48,-4),(44,-12),(32,-9),(24,-16),(12,-9)]),1.5)
def dragon(b,a,pos=(12,-26)):
    B=(pos[0],pos[1],b); P=dict(body=B)
    P["neck"]=chain_pose(B,(50,0),a["neck"]); P["head"]=chain_pose(P["neck"],(36,0),a["head"])
    P["tail1"]=chain_pose(B,(-16,-4),180+a["tail1"]); P["tail2"]=chain_pose(P["tail1"],(40,0),a["tail2"])
    P["leg"]=chain_pose(B,(6,-18),-90+a["leg"]); P["wing"]=chain_pose(B,(34,16),90+a["wing"])
    S=dict(body=body,neck=neck,head=head,tail1=tail1,tail2=tail2,leg=leg,wing=wing)
    out=[]
    for k,s in S.items():
        col={"wing":"orange","leg":"green","body":"green"}.get(k,"green")
        out.append((plate(place(s,P[k]),3.5,12),col))
        if k!="body": out.append((rod(4.5,1.2).translate([P[k][0],P[k][1],15.3]),"navy"))
    h=P["head"]; e=chain_pose(h,(18,4),0); out.append((rod(2.6,1).translate([e[0],e[1],15.3]),"white")); out.append((rod(1.3,1.5).translate([e[0],e[1],15.3]),"black"))
    out.append((rod(4.5,1.2).translate([pos[0],pos[1],15.3]),"navy"))
    return out
piv=(-62,6)
if __name__=="__main__":
    st=[(shell(low,xf(0,0,0)),"white"),(shell(hi,about(piv,125)),"white")]+dragon(70,dict(neck=-30,head=-40,tail1=-120,tail2=60,leg=60,wing=20))
    wi=[(shell(low,xf(0,0,0)),"white"),(shell(hi,xf(0,0,0)),"white")]+dragon(70,dict(neck=70,head=80,tail1=-60,tail2=-60,leg=-60,wing=20))
    pair("d1.png",st,wi,draft=True,tilt=58,yaw=-12)
