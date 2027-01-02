import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
def cap(pts):
    """tapered capsule chain: [(x,y,r),...]"""
    out=[]
    for a,b in zip(pts,pts[1:]):
        out.append(unary_union([Point(a[:2]).buffer(a[2],32),Point(b[:2]).buffer(b[2],32)]).convex_hull)
    return unary_union(out) if out else Point(pts[0][:2]).buffer(pts[0][2],32)
def smooth(s,r=3): return s.buffer(r,16).buffer(-2*r,16).buffer(r,16)
def plate(shape,z0,h,bev=2.0,n=5):
    """plate with a rounded top edge"""
    L=[solid2(shape,h-bev,z0)]
    for k in range(n):
        a0=(k)/n*math.pi/2; a1=(k+1)/n*math.pi/2
        ins=bev*(1-math.cos(a1)); s=shape.buffer(-ins)
        if s.is_empty: break
        L.append(solid2(s,bev*(math.sin(a1)-math.sin(a0))+.01,z0+h-bev+bev*math.sin(a0)-.005))
    return join(L)
def place(s,pose):
    x,y,a=pose
    return affinity.translate(affinity.rotate(s,a,origin=(0,0)),x,y)
def chain_pose(parent,at,ang):
    x,y,a=parent; c,s=math.cos(math.radians(a)),math.sin(math.radians(a))
    return (x+c*at[0]-s*at[1],y+s*at[0]+c*at[1],a+ang)
def egg(w,up,down,n=160):
    P=[]
    for k in range(n):
        t=2*math.pi*k/n; c,s=math.cos(t),math.sin(t)
        P.append((w*c*(1-0.10*max(0,s)**2*0),(up if s>0 else down)*s))
    return Polygon(P)
