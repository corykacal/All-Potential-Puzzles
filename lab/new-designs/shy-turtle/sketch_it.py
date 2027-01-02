"""Shy Turtle, parts at true size. python3 -B sketch_it.py [draft|final|check]"""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit"))); sys.path.insert(0,__file__.rsplit("/",1)[0])
from sketch import *
from solve import BOARDS, C
P,X0,Y0,SLOT,KN=8,9,10,5.4,2.35          # pitch, first column, first row, slot width, knob radius
SX=[1,1,-1,-1]; SY=[1,-1,1,-1]           # front left, front right, back left, back right. Head looks along +x
SHELL,BELLY,SKIN,INNER,KNOB="#4d7568","#d9c79b","#9ccf45","#46525c","orange"
def oval(a,b,n=2.8,k=200):
    t=np.linspace(0,2*math.pi,k,endpoint=False); c,s=np.cos(t),np.sin(t)
    return Polygon(np.c_[a*np.sign(c)*abs(c)**(2/n), b*np.sign(s)*abs(s)**(2/n)])
RIM,TOP=oval(77,65),oval(62,51,3)
def at(i,c,l): return SX[i]*(X0+P*c), SY[i]*(Y0+P*l)
def slots(B):
    o=[]
    for i,g in enumerate(B):
        o+=[path2([at(i,c,l),at(i,c,l+1)],SLOT) for c,l in g["v"]]+[path2([at(i,c,l),at(i,c+1,l)],SLOT) for c,l in g["s"]]
        o+=[path2([at(i,C-1,0),at(i,C,0)],SLOT),path2([at(i,C,0),at(i,C,5.1)],SLOT)]
    return unary_union(o)
ZB=19.6                                                                  # flat underside of the shell, just above the legs
POSTS=[(0,61),(0,-61),(69,27),(69,-27),(-69,27),(-69,-27)]
def dome(d=0):
    """layers from the brim up to the middle of the back"""
    q=[(77,65,0),(77,65,2.6)]+[(77*math.cos(t),65*math.cos(t),2.6+10.5*math.sin(t)) for t in np.radians([12,20,28,36,44,52,60,68,76,84])]
    return Manifold.batch_hull([solid2(oval(a-d,b-d,2.8-.5*z/13),.05,ZB+z-d) for a,b,z in q])
HEX=[Polygon([(x+11.4*a,5.2*b) for a,b in((1,0),(.55,1),(-.55,1),(-1,0),(-.55,-1),(.55,-1))]) for x in(-48,-24,0,24,48)]
def shell(B):
    s=dome(); cut=slots(B)
    rim=[LineString([(a*.80,b*.80),(a*1.1,b*1.1)]) for a,b in np.array(oval(77,65).exterior.coords)[4::10]]
    line=unary_union([LineString(oval(64,52.5).exterior.coords).buffer(.6)]+[r.buffer(.6) for r in rim])
    s-=(solid2(line,40,10)-dome(.9))-solid2(cut.buffer(1.6),60,0)
    s+=solid2([h.buffer(-.8).buffer(.8) for h in HEX],30,ZB)^dome(-1.2)                      # raised scutes along the back
    return s-solid2(cut,40,5)
def belly():
    b=Manifold.batch_hull([solid2(RIM.buffer(-7),.1,0),solid2(RIM.buffer(-1),5,3)])
    b-=solid2(RIM.buffer(-4),20,4)
    b+=solid2(RIM.buffer(-1)-RIM.buffer(-4),8.4,4); b-=box(60,31,30).translate([75,0,4.0])      # low wall that carries the legs
    b+=join([rod(2.4,ZB-4,24).translate([x,y,4]) for x,y in POSTS])
    for x in ARMS[0]: b-=solid2(path2([(x,2),(x,42)],6.7),9,-2)
    for x in ARMS[1]: b-=solid2(path2([(x,-2),(x,-42)],6.7),9,-2)
    t=solid2(Polygon([(-70,-7),(-70,7),(-96,1.6),(-97,0),(-96,-1.6)]).buffer(1),5,3)
    return b,t
ARMS=[(24,-16),(16,-24)]
def cam(h):
    """neck, head and the slanted-slot plate are one part. It moves h forward and pushes both bars h outward"""
    sl=[path2([(x,2),(x-40,42)],6.7) for x in ARMS[0]]+[path2([(x,-2),(x-40,-42)],6.7) for x in ARMS[1]]
    body=unary_union([Polygon([(30,-8),(30,8),(-10,48),(-56,48),(-64,40),(-40,0),(-64,-40),(-56,-48),(-10,-48)]),rect2(20,-8,30,8)])
    return (solid2(body,4,4.4)-solid2(unary_union(sl),9,2)).translate([h,0,0])
def head(h):
    n=Manifold.batch_hull([ball(7).scale([1,1.25,.95]).translate([54.5,0,12.4]),ball(7).scale([1,1.2,.95]).translate([66,0,12.2])])^box(200,40,13).translate([50,0,6.2])
    n+=Manifold.batch_hull([ball(3.6).scale([1,1,1.5]).translate([x,0,12.6]) for x in(36,58)])           # narrow back of the neck, runs between the bars
    k=Manifold.batch_hull([ball(12).scale([1.05,1.12,.58]).translate([67,0,12.3]),ball(8).scale([1,1.05,.68]).translate([80,0,11])])
    mouth=(ball(8.35).scale([1,1.05,.68]).translate([80,0,11])+ball(12.3).scale([1.05,1.12,.58]).translate([67,0,12.3]))^box(40,40,.9).translate([92,0,9])
    n+=solid2(rect2(30,-8,64,8),4,4.4)      # tongue under the neck, glued to the slotted plate
    return (n+k-mouth).translate([h,0,0]), join([ball(2.9).translate([75.5,s*8.6,14.2]) for s in(1,-1)]).translate([h,0,0])
def bar(i,h):
    """i=0 left, 1 right. Two slots let the legs step sideways, two pins ride in the slanted slots and in the belly"""
    s=1 if i==0 else -1
    b=solid2([rounded(92,10,3)]+[rect2(x-3,-10,x+3,0) if s>0 else rect2(x-3,0,x+3,10) for x in ARMS[i]],4,8.8)
    b-=solid2([path2([(u*X0,0),(u*(X0+4*P),0)],SLOT) for u in(1,-1)],9,6)
    b+=join([rod(3,9).translate([x,-8*s,.4]) for x in ARMS[i]])
    return b.translate([0,s*(Y0+h),0])
def flipper(i,c,h,parts=False):
    fr=SX[i]>0
    mid=[(0,0),(0,14),(2,24),(8,33),(16,40),(24,44)] if fr else [(0,0),(0,14),(2,24),(6,32),(12,38)]
    wid=[6,6,7,8.6,7.6,2.8] if fr else [6,6,7,8.4,6]
    t=np.linspace(0,len(mid)-1,40); q=np.arange(len(mid)); from_=lambda v:np.interp(t,q,v)
    sm=lambda v:np.convolve(np.pad(from_(v),4,mode="edge"),np.ones(9)/9,"valid")
    o=unary_union([Point(a,b).buffer(w,24) for a,b,w in zip(sm([m[0] for m in mid]),sm([m[1] for m in mid]),sm(wid))]).simplify(.03)
    f=solid2(o,4.4,13.2)+solid2(o.buffer(-.8),.8,17.6)+rod(KN,5,24).translate([0,0,8.6])
    k=rod(KN,20,32).translate([0,0,17]); cap=rod(KN,2.5,32).translate([0,0,34])+ball(3.5).translate([0,0,38])
    x,y=at(i,c,h/P)
    mv=lambda m:(m if fr else m.mirror([1,0,0])) if SY[i]>0 else (m if fr else m.mirror([1,0,0])).mirror([0,1,0])
    return [mv(m).translate([x,y,0]) for m in (f,k,cap)]
def scene(B,cols,h,lid=True):
    b,t=belly(); hd,ey=head(h)
    s=[(b,BELLY),(t,SKIN),(cam(h),INNER),(hd,SKIN),(ey,"black"),(bar(0,h),INNER),(bar(1,h),INNER)]
    for i,c in enumerate(cols):
        f,k,cap=flipper(i,c,h); s+=[(f,SKIN),(k,KNOB),(cap,KNOB)]
    return s+([(shell(B),SHELL)] if lid else [])
if __name__=="__main__":
    mode=(sys.argv[1:] or ["draft"])[0]; B=BOARDS["A"]; go=[g["start"] for g in B]; d=dict(tilt=57,yaw=35)
    if mode=="draft": pair("lab/p.png",scene(B,go,0),scene(B,[4]*4,40),draft=True,**d); film("lab/q.png",[scene(B,go,0,False),scene(B,[4]*4,40,False)],draft=True,tilt=65,yaw=38)
    if mode=="final": pair("pair.png",scene(B,go,0),scene(B,[4]*4,40),**d)
    if mode=="how":
        # tucked; a sweep stopped by one leg; the breath that lets two legs change places; all in their lanes and out
        fr=[(go,0),([2,2,0,1],8),([4,2,2,3],16),([4,4,4,4],0),([4,4,4,4],40)]
        film("how.png",[scene(B,c,h) for c,h in fr[1:]],columns=2,tilt=66,yaw=35,zoom=1.0)
    if mode=="check":
        from solve import rules
        S=shell(B); leg=lambda i,c,h: join(flipper(i,c,h))
        def trial(text,c,h0,h1):
            hit={}
            for i in range(4):
                for k in range(41):
                    h=h0+(h1-h0)*k/40
                    if clash(leg(i,c[i],h),S)>1: hit[i]=round(h,1); break
            print(text,"columns",c,"from",h0,"to",h1,"mm:","free" if not hit else "stopped: "+", ".join("leg %d at %.1f mm"%z for z in hit.items()))
        trial("start, pull the head",go,0,40); trial("first good breath",[2,2,0,1],0,8); trial("the same legs pulled further",[2,2,0,1],8,40); trial("all in their lanes",[4]*4,0,40)
        for z in (0,.2,.3,.6,1): print("  step sideways of leg 0 in row 1, sweep off by %.1f mm:"%z, "free" if not any(clash(leg(0,2+k/16,8+z),S)>1 for k in range(17)) else "stopped")
