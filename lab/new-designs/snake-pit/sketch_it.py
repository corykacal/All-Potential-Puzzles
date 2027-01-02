"""True-size parts, pictures and contact checks. python3 -B sketch_it.py [draft]"""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit"))); sys.path.insert(0,__file__.rsplit("/",1)[0] if "/" in __file__ else ".")
from sketch import *; from solve import *
R=28.0; A=R/(3**.5/2); ARC=R*math.pi/3; PITCH=14.4; OVER=.4
SLOT,CAV,NECK,FOOT=3.9,6.6,3.2,5.9             # widths: slot, cavity under it, neck, foot
FLOOR,TOP=2.0,7.0; RIDE=.4; BW=14.0            # slab: cavity floor and top; gap under the bodies; body width
C=[np.array([3**.5*(q+r/2),1.5*r])*A for q,r in HEX]; V=[np.array(p)*A for p in POS]
ADJ=graph()
OUT=[(1,1),(-1,2),(-2,1),(-1,-1),(1,-2),(2,-1)]            # centres outside the slab: six short links join neighbouring outer rings
LINK=[np.array([3**.5*(q+r/2),1.5*r])*A for q,r in OUT]; CC=C+LINK
def ringof(a,b,c):
    k=next((k for k,v in enumerate(RINGS) if a in v and b in v and c in v),None)
    return k if k is not None else 7+min(range(6),key=lambda j:np.linalg.norm(LINK[j]-V[b]))
def curve(p,stones=(),shift=0,ends=None):
    """centre line of a snake on path p (p[0] tail, p[-1] head), moved on by shift arcs. ends: the next spot past tail and head"""
    bad={tuple(sorted(s)) for s in stones}; out=[]
    def nxt(a,b): return next((w for w in ADJ[b] if w!=a and tuple(sorted((w,b))) not in bad),next(w for w in ADJ[b] if w!=a))
    e=list(ends or (None,None)); t=e[0] if e[0] is not None else nxt(p[1],p[0]); h=e[1] if e[1] is not None else nxt(p[-2],p[-1])
    q=[t]+list(p)+[h]; h2=nxt(p[-1],h) if shift else None
    if h2 is not None: q.append(h2)
    for i in range(1,len(q)-1):
        k=ringof(*q[i-1:i+2]); m0=(V[q[i-1]]+V[q[i]])/2-CC[k]; m1=(V[q[i]]+V[q[i+1]])/2-CC[k]
        a0=math.atan2(m0[1],m0[0]); a1=math.atan2(m1[1],m1[0]); da=(a1-a0+math.pi)%(2*math.pi)-math.pi
        for s in np.linspace(0,1,25)[(1 if out else 0):]: out.append(CC[k]+R*np.array([math.cos(a0+da*s),math.sin(a0+da*s)]))
    L=LineString(out); a=(.5-OVER+shift)*ARC; return L,a,a+(len(p)-1+2*OVER)*ARC
def feet(p,**k):
    """foot positions from head to tail, all exactly PITCH apart and all on the slot's centre line"""
    L,a,b=curve(p,**k); s=b-9.0; out=[L.interpolate(s)]
    while True:
        lo,hi=s-PITCH*1.1,s-PITCH*.95
        if lo<a+2: break
        for _ in range(40):
            m=(lo+hi)/2
            if L.interpolate(m).distance(out[-1])>PITCH: lo=m
            else: hi=m
        s=hi; out.append(L.interpolate(s))
    return [np.array([q.x,q.y]) for q in out],L,a,b
def orient(m,o,d): a=math.degrees(math.atan2(d[1],d[0])); return m.rotate([0,0,a]).translate([o[0],o[1],TOP+RIDE])
def dome(pts,n=20): return Manifold.batch_hull([Manifold.sphere(r,n).translate([x,y,z]) for x,y,z,r in pts])
def flat(m): return m^box(80,80,60)
def scale_(l,w,h):
    """one body link, front foot at 0, back foot at -l"""
    b=flat(dome([(1,w/2-3,2,3),(1,-w/2+3,2,3),(-l+5,w/2-3.4,1.5,3),(-l+5,-w/2+3.4,1.5,3),(-l-1,0,1.5,3),(0,0,h-2.5,2.5),(-l+3,0,h-4.2,2.5)],24))
    return b
def snake(p,color,mark,name="snake",**k):
    f,L,a,b=feet(p,**k); parts=[];marks=[];n=len(f)
    tip=L.interpolate(b); d=np.array([tip.x,tip.y])-f[0]; d/=np.linalg.norm(d)
    hd=flat(dome([(-3.5,5.2,3,3.4),(-3.5,-5.2,3,3.4),(-5,0,6.5,3.2),(1,4.6,3,2.9),(1,-4.6,3,2.9),(2,0,6,2.8),(6.6,2.2,2.6,2.3),(6.6,-2.2,2.6,2.3),(6.4,0,3.6,2.4)],32))
    hd=hd-solid2(Polygon([(1,-12),(12,-12),(12,12),(1,12)]),.7,2.3)
    eye=[Manifold.sphere(1.9,24).translate([1.6,s*4.5,6.0]) for s in (1,-1)]; pup=[Manifold.sphere(1.1,16).translate([2.5,s*5.3,6.6]) for s in (1,-1)]
    parts.append(orient(hd,f[0],d)); E=[orient(join(eye),f[0],d)]; P=[orient(join(pup),f[0],d)]
    for i in range(n-1):
        u=f[i]-f[i+1]; u/=np.linalg.norm(u); t=i/(n-1); w=BW-(2.5*max(0,t-.55)/.45); h=7.6-2.0*t
        m=scale_(PITCH,w,h); parts.append(orient(m,f[i],u))
        if i: marks.append(orient(dome([(-3,0,h-.9,1.1),(-7,2.7,h-2.6,1.1),(-7,-2.7,h-2.6,1.1),(-10.5,0,h-3.1,1.1)],12),f[i],u))
    tl=L.interpolate(a); u=np.array([tl.x,tl.y])-f[-1]; g=np.linalg.norm(u); u/=g
    parts.append(orient(flat(dome([(0,0,2,3.8),(g-4.2,0,2,4.2)],24)),f[-1],u))
    marks.append(orient(tube(4.4,3.2,1.2).rotate([0,90,0]).translate([g-5,0,2])^box(60,60,40),f[-1],u))
    pin=rod(FOOT/2,1.0)+rod(FOOT/2,(FOOT-NECK)/2,64,NECK/2).translate([0,0,1.0])+rod(NECK/2,TOP-FLOOR+2)
    pins=join([pin.translate([x,y,FLOOR+.3]) for x,y in f])
    return [(join(parts),color),(join(marks),mark),(join(E),"white"),(join(P),"black"),(pins,mark)]
def rings2(w):
    g=[Point(*c).buffer(R+w/2,64).difference(Point(*c).buffer(R-w/2,64)) for c in C]
    for c in LINK:                                              # 60 degrees of a ring, facing the middle
        a=math.degrees(math.atan2(-c[1],-c[0])); t=np.radians(np.linspace(a-30,a+30,40))
        g.append(LineString([(c[0]+R*math.cos(x),c[1]+R*math.sin(x)) for x in t]).buffer(w/2,16))
    return unary_union(g)
SR=3*R+13.0                                    # slab radius
GEMR=23.0                                      # foot of the gem
def slab():
    hexa=disc2(SR)
    low=solid2(hexa,FLOOR+.01)
    body=solid2(hexa,TOP-FLOOR,FLOOR)-solid2(rings2(CAV),1.4,FLOOR)
    for i in range(8): body-=solid2(rings2(CAV-(CAV-SLOT)*(i+1)/8),.5,FLOOR+1.4+i*(CAV-SLOT)/2/8)
    body-=solid2(rings2(SLOT),9,FLOOR)
    body-=rod(GEMR+.4,5).translate([0,0,TOP-1.8])
    rim=tube(SR+4,SR,TOP+4); groove=join([box(2,5,3).translate([0,SR+3.4,TOP+2.6]).rotate([0,0,10*k]) for k in range(36)])
    return low,body,rim-groove
def gem():
    f=rod(GEMR,1.6,96); pts=lambda r,n,z,o=0:[(r*math.cos(math.radians(360/n*i+o)),r*math.sin(math.radians(360/n*i+o)),z) for i in range(n)]
    g=Manifold.hull_points(np.array(pts(17,8,1.6)+pts(18.5,8,6,22.5)+pts(11,8,15)))
    return f,g
def stone(e):
    a,b=e; m=(V[a]+V[b])/2; k=next(k for k,v in enumerate(RINGS) if a in v and b in v); d=m-C[k]
    s=solid2(unary_union([rect2(-8.5,0,8.5,11),Point(0,11).buffer(8.5,32)]),4.0,-2).rotate([90,0,0])
    s-=solid2(unary_union([rect2(-5.5,3,5.5,11),Point(0,11).buffer(5.5,32)]),1.0,1.3).rotate([90,0,0])+solid2(unary_union([rect2(-5.5,3,5.5,11),Point(0,11).buffer(5.5,32)]),1.0,-2.3).rotate([90,0,0])
    return s.rotate([0,0,math.degrees(math.atan2(d[1],d[0]))]).translate([m[0],m[1],TOP])
COL=[("yellow","#a8641c"),("green","#1f5b2c"),("blue","#173f73")]
BASE=slab()
def scene(s,stones,gemat=None,cols=COL,**k):
    out=[(BASE[0],"#2b3644"),(BASE[1],"#aeb5ba"),(BASE[2],"navy")]+[(stone(e),"#46566a") for e in stones]
    f,g=gem(); z=[0,0,TOP-1.7] if gemat is None else gemat
    out+=[(f.translate(z),"#b5202a"),(g.translate(z),"#e0242f")]
    for p,c in zip(s,cols): out+=snake(p,*c,stones=stones)
    return out
