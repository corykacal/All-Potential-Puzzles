import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import *
P=38.; W=37.3; B=28.; G=16.5; L=15.; H=15.; N=5; T=12.     # pitch, slice width, body height, gap between floors, legs, tall, columns, thickness
def R(x0,y0,x1,y1): return rect2(x0,y0,x1,y1)
def C(x,y,r): return Point(x,y).buffer(r,32)
def E(x,y,rx,ry,a=0): return affinity.translate(affinity.rotate(affinity.scale(C(0,0,1),rx,ry),a,origin=(0,0)),x,y)
def U(*a): return unary_union([x for x in a])
def line(pts,w): return LineString(pts).buffer(w/2,16)
def curve(f,t0,t1,n=40): return [f(t0+(t1-t0)*i/n) for i in range(n+1)]
def soft(s,r=1.2): return s.buffer(-r,16).buffer(2*r,16).buffer(-r,16)
BOX=R(0,-L,W,B+H)
def slab(s,z0,z1,ch=1.0,k=8):
    """plate with a 45 degree chamfer round the top"""
    out=[solid2(s,z1-z0-ch,z0)]
    for i in range(k):
        q=s.buffer(-ch*(i+.5)/k,12)
        if not q.is_empty: out.append(solid2(q,ch/k+.001,z1-ch+ch*i/k))
    return join(out)
def foot():
    """square dovetail foot under every slice: 18 mm at the neck, 24 mm at the bottom"""
    n,w,h=18.,24.,3.
    return join(solid2(R(-n/2,-n/2,n/2,n/2),1.0,-.95),Manifold.hull_points([(x*a/2,y*a/2,z) for a,z in((w,-3.6),(n,-.9)) for x in(-1,1) for y in(-1,1)])).translate([W/2,B/2,0])
OUT={}; _names=[]
def piece(s,inlays):
    """s: outline. inlays: (shape,colour), set flush into the face, drawn 0.3 proud so that they can be seen"""
    OUT[_names.pop(0)]=s
    body=slab(s,0,T)+foot(); out=[]
    for q,c in inlays:
        q=q&s.buffer(-.02)
        if not q.is_empty: out.append((solid2(q,1.6,T-1.25),c))
    return [(body,"MAIN")]+out
# ---- dog, facing left
def dog():
    _names[:]=list("ABCD")
    body=R(0,0,W,B)
    # head
    chest=U(R(17,0,W,B),E(19,12,13,12.5),R(19,0,W,20))
    head=U(E(21,32,10.5,10.8),line([(21,31.5),(8.5,28.6)],11.5),line([(20,28),(8,25.6)],7),C(3.9,30.6,3.3),Polygon([(14,10),(W,0),(W,B),(30,34),(14,28)]))
    h=soft(U(chest,head),1.5)&BOX
    ear=soft(U(E(28,27.5,5.6,11.5,10),E(26,36,4,4)),1)
    a=piece(h,[(ear,"DARK"),(C(3.6,31,3.1),"black"),(C(15.2,35.6,1.75),"black"),(line([(9,19.5),(15,15),(23,13),(W+2,14)],4.6).difference(ear.buffer(.01)),"TRIM")])
    def leg(x,w=8.5,f=3.2): return U(R(x,-L,x+w,6),E(x+w/2-f/2,-L+2.7,(w+f)/2,2.7),R(x-f/2+1,-L,x+w-1,-L+2))
    fr=soft(U(body,leg(5.2),leg(24)),1.3)&BOX; fr=U(fr,R(0,1.5,W,B))
    def back(x,w=8.): return U(line([(x+3,2),(x+7.5,-7),(x+5,-L+3)],w),E(x+2,-L+2.9,7.6,2.9))
    hi=U(soft(U(body,back(4.2),back(23.5)),1.0)&BOX,R(0,1.5,W,B))
    arc=line(curve(lambda t:(15+11.5*math.cos(t),5+13*math.sin(t)),-.5,2.9),1.3)
    sad=E(W,B+1,23,15); sad2=E(0,B+1,17,15)
    bb=piece(fr,[(sad,"DARK")]); c=piece(hi,[(sad2,"DARK"),(arc.difference(sad2),"DARK")])
    t=soft(U(R(0,0,18,B),E(17,13.6,15,14.4),line(curve(lambda t:(20+13*math.sin(t*1.15),21+20*t-1.5*t*t),0,1),6)),1.2)&BOX
    t=U(t,R(0,0,12,B)); d=piece(t,[])
    return [a,bb,c,d]
def cat():
    _names[:]=list("abcd")
    body=R(0,0,W,B)
    face=U(E(17,29,13,11.2),Polygon([(4.6,31),(5.6,42.8),(14.5,38)]),Polygon([(29.4,31),(28.4,42.8),(19.5,38)]))
    h=soft(U(face,Polygon([(9,0),(W,0),(W,B),(20,B),(9,20)]),E(17,10,10.5,10.4)),.7)&BOX
    eyeL=E(11.8,30.4,2.5,3);eyeR=E(22.2,30.4,2.5,3)
    a=piece(h,[(U(E(17,10.5,6.4,8.8),E(17,22.6,5.6,4)),"SOCK"),(eyeL,"EYE"),(eyeR,"EYE"),(E(11.8,30.4,.85,2.4),"black"),(E(22.2,30.4,.85,2.4),"black"),(Polygon([(15,26.4),(19,26.4),(17,24)]).buffer(.4),"pink"),(U(Polygon([(7.2,36.5),(7.6,40.6),(11,38.2)]),Polygon([(26.8,36.5),(26.4,40.6),(23,38.2)])).buffer(.3),"pink")])
    def leg(x,w=7): return U(R(x,-L,x+w,6),E(x+w/2-1,-L+2.5,(w+2.4)/2,2.5),R(x-.5,-L,x+w-1,-L+2))
    sock=R(-5,-L-1,W+5,-L+5.2)
    fr=U(soft(U(body,leg(4.6),leg(25.5)),1.2)&BOX,R(0,1.5,W,B)); 
    def back(x,w=6.6): return U(line([(x+3,2),(x+7.5,-7),(x+5,-L+3)],w),E(x+2.6,-L+2.6,6.6,2.6))
    hi=U(soft(U(body,back(4.8),back(24)),.9)&BOX,R(0,1.5,W,B)); boot=R(-5,-L-1,W+5,-7)
    arc=line(curve(lambda t:(15+11.5*math.cos(t),5+13*math.sin(t)),-.5,2.9),1.3)
    pat=E(W,B+1,15,13); pat2=E(0,B+1,23,13)
    bb=piece(fr,[(sock,"SOCK"),(pat,"SOCK")]); c=piece(hi,[(boot,"SOCK"),(pat2,"SOCK"),(arc.difference(pat2),"SOCK")])
    tail=line(curve(lambda t:(17+9.5*t+6.5*math.sin(3.6*t),20+20.2*t),0,1),5.4)
    t=soft(U(R(0,0,18,B),E(16,13.6,14.5,14.4),tail),1)&BOX; t=U(t,R(0,0,12,B))
    d=piece(t,[(tail&R(0,36.3,W,60),"SOCK")])
    return [a,bb,c,d]
FW=6.; Z0=6.; RIM=Z0+8      # frame, height of the floor, height of the rim
y0=L+.6; y1=y0+B+G; IN=R(0,0,N*P,y1+B+H+.6); RUNGS=(0,2,4)
def net(w,end=0):
    c0=y0+B/2; c1=y1+B/2; x0=P/2-w/2; x1=N*P-P/2+w/2+end
    return U(R(x0,c0-w/2,x1,c0+w/2),R(x0,c1-w/2,x1,c1+w/2),*[R((i+.5)*P-w/2,c0,(i+.5)*P+w/2,c1) for i in RUNGS])
def tray():
    """one print: floor with three-rung dovetail groove. The right wall is a second print that closes the two open ends"""
    t=slab(IN.buffer(FW,16),0,RIM,1.2)-solid2(IN,30,Z0)
    k=8
    for i in range(k): t=t-solid2(net(18.6+6*(1-(i+.5)/k)),3/k+.01,2.6+3*i/k-.005)
    t=t-solid2(net(18.6),2,5.55)-solid2(net(24.6),.9,1.8)
    return t
def track(): return solid2(net(24.4),.3,1.8)       # paper-thin light layer in the bottom of the groove
PAL=dict(dog=dict(MAIN="orange",DARK="brown",TRIM="teal"),cat=dict(MAIN="black",SOCK="white",EYE="lime"),tray="#93a5b1",track="navy")
def put(parts,pal,col,fl): return [(m.translate([col*P+.35,(y1 if fl else y0),Z0+.3]),pal.get(c,c)) for m,c in parts]
_c=None
def scene(text,pal=PAL):
    global _c
    if _c is None: _c=(tray(),CAT,DOG)
    t,ca,do=_c; out=[(t,pal["tray"]),(track(),pal["track"])]
    for fl,row in zip((1,0),text.split("/")):
        for i,ch in enumerate(row):
            if ch in "abcd": out+=put(ca["abcd".index(ch)],pal["cat"],i,fl)
            if ch in "ABCD": out+=put(do["ABCD".index(ch)],pal["dog"],i,fl)
    return out
CAT=cat(); DOG=dog()
if __name__=="__main__":
    D=dict(draft=True,size=(620,500)) if "draft" in sys.argv else {}
    here=__file__.rsplit("/",1)[0]+"/"
    V=dict(tilt=66,yaw=-7,zoom=1.06)
    pair(here+"pair.png",scene("abCD./ABcd."),scene("abcd./ABCD."),**V,**D)
