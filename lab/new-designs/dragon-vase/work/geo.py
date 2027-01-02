import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
import numpy as np
C,S=6,5
R0=26.0; RI,RT0,RT1,RO=20.0,21.6,24.4,30.0      # inside, tongue from/to, outside
W=2*math.pi*R0/C; H=32.0; GAP=.35; TONG=3.0
Z0=26.0                                            # lowest point of the crown's notches
ZT=Z0+(S+1)*H/2                                    # top of the shard zone
HR,HT=31.0,4.9                                     # dragon: helix radius, body radius
def bend(flat):
    def f(v):
        a=v[:,0]/R0; r=v[:,2]; return np.c_[r*np.cos(a),r*np.sin(a),v[:,1]]
    return flat.refine_to_length(3.0).warp_batch(f)
def slab(shape,r0,r1): return solid2(shape,r1-r0,r0)
def sh(shape,dx,dy): return affinity.translate(shape,dx,dy)
def up(shape,d): return unary_union([sh(shape,0,d*k/12) for k in range(13)])
def diamond(s,i):
    x,y=(2*i-s)*W/2,(s+1)*H/2+Z0
    return Polygon([(x-W/2,y),(x,y-H/2),(x+W/2,y),(x,y+H/2)])
def area(cells): return unary_union([diamond(s,i).buffer(.01,join_style=2) for s,i in cells])
def wallpart(shape,tong=True,groove=True,chamf=.9):
    a=shape.buffer(-GAP/2,join_style=2); b=shape.buffer(-GAP/2-chamf,join_style=2)
    body=slab(a,RI,RO-chamf)+slab(b,RO-chamf-.01,RO)
    if tong: body=body+slab(up(a,TONG),RT0,RT1)
    if groove: body=body-slab(shape.buffer(1,join_style=2).difference(sh(a,0,TONG+.5)),RT0-GAP,RT1+GAP)
    return bend(body)
def helix(s0,s1,rad=HR,r=HT,i0=0,n=90,taper=None):
    """points of the lane through cells (s,i0+s); s runs along the height"""
    pts=[]
    for k in range(n+1):
        s=s0+(s1-s0)*k/n; x=(s+2*i0)*W/2; y=(s+1)*H/2+Z0; a=x/R0
        pts.append((rad*math.cos(a),rad*math.sin(a),y))
    return pts
def channel(top=S+4): return sweep_tube(helix(-1.12,top,n=120),HT+.35,20)
def base():
    foot=revolve2([(0,0),(22,0),(24,2),(24,5),(22.5,8),(RO-3,16),(RO,21),(RO,Z0+.1),(0,Z0+.1)])
    inner=rod(RI,200).translate([0,0,6])
    out=foot-inner
    zig=[]
    for s in (-2,-1):
        for i in range(-1,C+1): zig.append((s,i))
    strip=Polygon([(-.5,Z0-2),(2*math.pi*R0+.5,Z0-2),(2*math.pi*R0+.5,Z0+H),(-.5,Z0+H)])
    crown=unary_union([diamond(-1,i) for i in range(-1,C+1)]+[rect2(-.5,Z0-2,2*math.pi*R0+.5,Z0+.05)]).intersection(strip)
    for lo,hi in ((-.3,math.pi*R0+.3),(math.pi*R0-.3,2*math.pi*R0+.3)):
        out=out+wallpart(crown.intersection(rect2(lo,0,hi,300)).buffer(GAP/2,join_style=2) if False else crown.intersection(rect2(lo,0,hi,300)),groove=False)
    return out
def cap():
    zt=ZT
    solid=revolve2([(0,zt-.1),(RO,zt-.1),(RO,zt+2),(RO-3.5,zt+9),(17,zt+17),(13.5,zt+24),(13,zt+32),(16,zt+40),(19,zt+43),(19,zt+45.5),(0,zt+45.5)])
    inner=revolve2([(0,zt-1),(RI,zt-1),(RI,zt+3),(14,zt+14),(10.5,zt+22),(10,zt+32),(13,zt+40),(16,zt+46),(0,zt+46)])
    out=solid-inner
    teeth=unary_union([diamond(S,i) for i in range(-1,C+4)]+[rect2(-.5,zt-.05,2*math.pi*R0+.5,zt+1)])
    for lo,hi in ((-.3,math.pi*R0+.3),(math.pi*R0-.3,2*math.pi*R0+.3)):
        p=teeth.intersection(rect2(lo,zt-H,hi,zt+1))
        a=p.buffer(-GAP/2,join_style=2)
        part=slab(p,RI,RO)-slab(teeth.buffer(1,join_style=2).difference(unary_union([sh(teeth,0,TONG+.5)])).intersection(rect2(lo-2,zt-H-2,hi+2,zt-.5)),RT0-GAP,RT1+GAP)
        # gap under the teeth
        part=part-slab(rect2(lo-2,zt-H-5,hi+2,zt+5).difference(sh(teeth,0,GAP*.7)).intersection(rect2(lo-2,zt-H-5,hi+2,zt-.5)),RI-1,RO+1)
        out=out+bend(part)
    return out
def parse(t):
    """'0.0* 1.0 / ...' -> list of (cells, channel cells)"""
    r=[]
    for q in t.split("/"):
        q=q.split()
        if not q: continue
        c=[tuple(map(int,x.rstrip("*").split("."))) for x in q]; r.append((c,[c[k] for k in range(len(q)) if q[k].endswith("*")]))
    return r
def shard(cells,ch=None):
    return wallpart(area(cells))-(ch if ch is not None else channel())
def dragon():
    n=110; pts=helix(-1.0,S+2.6,n=n); b=[]
    rr=lambda k: HT*min(1,.35+.65*k/18)
    for k,p in enumerate(pts): b.append(Manifold.sphere(rr(k),20).translate(list(map(float,p))))
    body=join([Manifold.batch_hull([b[k],b[k+1]]) for k in range(n)])
    return body
def along(s,rad,side=0,i0=0):
    """a point beside the lane: s along it, rad from the axis, side mm across it"""
    x=(s+2*i0)*W/2; y=(s+1)*H/2+Z0; L=math.hypot(W/2,H/2)
    x-=side*(H/2)/L; y+=side*(W/2)/L; a=x/R0
    return np.array([rad*math.cos(a),rad*math.sin(a),y])
def hull_pts(ps,r=.7): return Manifold.batch_hull([Manifold.sphere(q if (q:=(p[1] if isinstance(p,tuple) else r)) else r,14).translate(list(map(float,p[0] if isinstance(p,tuple) else p))) for p in ps])
def dragon():
    """gold body (a true screw of constant radius where it runs in the channel), fins outside the wall, head above the shoulder"""
    n=110; s0,s1=-1.0,S+2.35; pts=helix(s0,s1,n=n); b=[]
    for k,p in enumerate(pts):
        f=k/n; r=HT*min(1,.30+.70*min(1,k/26))
        b.append(Manifold.sphere(r,20).translate(list(map(float,p))))
    parts=[Manifold.batch_hull([b[k],b[k+1]]) for k in range(n)]
    for k in range(17):                                   # back fins
        s=s0+1.0+k*(s1-s0-1.25)/16.2; h=3.6+1.6*math.sin(math.pi*min(1,(k+2)/18))
        parts.append(hull_pts([(along(s-.17,HR+HT-1.6),1.0),(along(s+.17,HR+HT-1.6),1.0),(along(s-.22,HR+HT+h),.45)]))
    for side in (-1,1):                                   # tail fan, outside the wall
        parts.append(hull_pts([(along(s0+.1,HR+2.2),.9),(along(s0+.75,HR+2.6),1.0),(along(s0+.25,HR+3.2,side*7),.6)]))
    e=s1                                                   # head
    A=lambda ds,dr,side,r: (along(e+ds,HR+dr,side),r)
    parts.append(hull_pts([A(-.25,0,0,5.0),A(.30,.5,3.0,4.6),A(.30,.5,-3.0,4.6)]))           # skull
    parts.append(hull_pts([A(.35,1.2,2.6,3.6),A(.35,1.2,-2.6,3.6),A(1.00,1.6,1.8,2.2),A(1.00,1.6,-1.8,2.2)]))   # upper jaw
    parts.append(hull_pts([A(.25,-3.2,2.2,2.2),A(.25,-3.2,-2.2,2.2),A(.86,-4.6,1.2,1.3),A(.86,-4.6,-1.2,1.3)])) # lower jaw
    for side in (-1,1):
        parts.append(hull_pts([A(.25,3.6,side*3.4,1.9),A(-.25,6.8,side*5.2,1.3)])); parts.append(hull_pts([A(-.25,6.8,side*5.2,1.3),A(-.85,8.2,side*5.6,.6)])) # horns
        parts.append(hull_pts([A(1.0,3.2,side*1.5,1.3)]))                                        # nostrils
        parts.append(hull_pts([A(.0,0,side*5.5,1.6),A(-.45,1.0,side*9.5,.6),A(-.35,-2,side*5,1.2)])) # cheek fins
    return join(parts)
def eyes():
    e=S+2.35; return join([Manifold.sphere(1.9,20).translate(list(map(float,along(e+.42,HR+3.2,side*4.9)))) for side in (-1,1)])
