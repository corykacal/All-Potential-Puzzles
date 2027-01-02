import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
p=29.; b=27.; G=20.; l=14.; h=14.; n=7
def R(x0,y0,x1,y1): return rect2(x0,y0,x1,y1)
def C(x,y,r): return Point(x,y).buffer(r,32)
def S(*pts,w=6): return LineString(pts).buffer(w/2,16)
w=p-.7
T=13
def up(shape,z,t): return solid2(shape,t,z)
# each slice in local coords: x 0..w, y 0..b is the body, legs below 0, tall above b
def cell(s): return s & R(0,-l,w,b+h)
def head():
    s=cell(R(10,0,w,b).union(C(10+4,9,9)).union(R(12,10,w-1,b+4)).union(C(17,b+3,9.5)).union(S((6,b+2),(16,b+4),w=10)).union(C(4.5,b+1.5,4.3)))
    return [(up(s,0,T),"orange"),(up(affinity.rotate(affinity.scale(C(0,0,6),.75,1.35),12).__class__(affinity.translate(affinity.rotate(affinity.scale(C(0,0,6),.75,1.4),14),22,b-1).exterior.coords)&R(0,0,w,b+h),T,2),"brown"),(up(C(3.4,b+3.4,2.6),T-2,3.2),"black"),(up(C(12.5,b+6.6,1.7),T,1),"black"),(up(R(11,7,w,12),T,1.2),"red")]
def sweater(s,cols=("red","white")):
    return s
def legs(front):
    xs=(4,17) if front else (5,17)
    s=R(0,0,w,b)
    for x in xs: s=s.union(R(x,-l,x+7.5,2)).union(R(x-3.2,-l,x+7.5,-l+4.5).buffer(1.2).buffer(-1.2))
    s=cell(s.buffer(-1.5).buffer(3).buffer(-1.5).union(R(0,0,w,b)))
    return s
def strip(k0,cols,base,z=T,t=1.0):
    out=[];m=4;dw=w/m
    for i in range(m): out.append((up(R(i*dw,0,(i+1)*dw,b)&base,z,t),cols[(i+k0)%2]))
    return out
def front(): s=legs(1); return [(up(s,0,T),"orange")]+strip(0,("red","white"),R(0,0,w,b))
def belly(k=0): s=R(0,0,w,b); return [(up(s,0,T),"orange")]+strip(k,("red","white"),s)
def hind(): s=legs(0); return [(up(s,0,T),"orange"),(up(C(14,12,9.5),T,1.2),"orange")]
def tail():
    s=cell(R(0,0,14,b).union(C(13,13.5,13.5)).union(S((14,b-5),(20,b+1),(23.5,b+10.6),w=5)))
    return [(up(s,0,T),"orange")]
pieces=[head(),front(),belly(),belly(),hind(),tail()]
mar=1.0
y0=l+mar; y1=l+b+G+mar   # body bottoms of the two floors
def place(k,col,fl): return [(m.translate([col*p+.35,(y0 if fl==0 else y1),4]),c) for m,c in pieces[k]]
def tray(bay=(2,5),roof=True):
    a=R(0,0,n*p,l+b+h+4)
    top=y1+b+h+2
    u=R(bay[0]*p,10,bay[1]*p,top)
    inner=a.union(u)
    outer=inner.buffer(6,16)
    if roof: 
        cx=(bay[0]+bay[1])/2*p; outer=outer.union(Polygon([(bay[0]*p-14,top+4),(bay[1]*p+14,top+4),(cx,top+34)]).buffer(3))
    t=solid2(outer,11)-solid2(inner,20,4)
    return [(t,"navy")]
def scene(pos): 
    s=tray()
    for k,(c,f) in enumerate(pos): s+=place(k,c,f)
    return s
if __name__=="__main__":
    win=scene([(i+.5 if 0 else i,0) for i in range(6)])
    # hard start  ##.e.##/cdfba..
    def parse(t):
        u,d=t.split("/"); pos=[None]*6
        for i,ch in enumerate(u):
            if ch in "abcdef": pos["abcdef".index(ch)]=(i,1)
        for i,ch in enumerate(d):
            if ch in "abcdef": pos["abcdef".index(ch)]=(i,0)
        return pos
    pair("dA.png",scene(parse("##e.b##/.f.cda.")),win,draft=True,tilt=62,yaw=-12,size=(700,560))
