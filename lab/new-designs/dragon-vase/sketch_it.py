"""Dragon Vase: true parts, contact checks and pictures. python3 sketch_it.py draws, python3 sketch_it.py check tests contacts."""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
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
def keep(shape,d):
    out=shape
    for k in range(1,13): out=out.intersection(sh(shape,0,d*k/12))
    return out
def diamond(s,i):
    x,y=(2*i-s)*W/2,(s+1)*H/2+Z0
    return Polygon([(x-W/2,y),(x,y-H/2),(x+W/2,y),(x,y+H/2)])
def area(cells): return unary_union([diamond(s,i).buffer(.01,join_style=2) for s,i in cells])
def wallpart(shape,tong=True,groove=True,chamf=.9):
    a=shape.buffer(-GAP/2,join_style=2); b=shape.buffer(-GAP/2-chamf,join_style=2)
    body=slab(a,RI,RO-chamf)+slab(b,RO-chamf-.01,RO)
    if tong: body=body+slab(up(a,TONG),RT0,RT1)
    if groove: body=body-slab(shape.buffer(1,join_style=2).difference(keep(a,TONG+.5)),RT0-GAP,RT1+GAP)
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
    teeth=unary_union([diamond(S,i) for i in range(-2,C+5)]+[rect2(-9,zt-.05,2*math.pi*R0+9,zt+25)])
    a=teeth.buffer(-GAP/2,join_style=2)
    for lo,hi in ((-.3,math.pi*R0+.3),(math.pi*R0-.3,2*math.pi*R0+.3)):
        win=rect2(lo,zt-H,hi,zt+9)
        out=out+bend(slab(a.intersection(rect2(lo,zt-H,hi,zt+1)),RI,RO))
    for lo,hi in ((-1,math.pi*R0+1),(math.pi*R0-1,2*math.pi*R0+1)):
        out=out-bend(slab(teeth.buffer(1,join_style=2).difference(keep(a,TONG+.5)).intersection(rect2(lo,zt-H-2,hi,zt+TONG+2)),RT0-GAP,RT1+GAP))
        out=out-bend(slab(teeth.buffer(1,join_style=2).difference(a).intersection(rect2(lo,zt-H-2,hi,zt+2)),RI-.5,RO+1))
    return out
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

# ---------- the vase, whole and wrongly filled ----------
from solve import Kit, parse, BREAK
P=parse(BREAK); w=Kit(C,S); ROAD=channel()
TIL,KEYS=w.tilings(P); SEAT={q:(s0,i0) for m,q,s0,i0 in TIL[0]}
cells=lambda q,s0,i0:[(s+s0,i+i0) for s,i in KEYS[q][0]]
SHARD={q:shard(cells(q,*SEAT[q]),ROAD) for q in SEAT}; ROADCUT=sweep_tube(helix(S-.2,S+4,n=60),HT+.35,20)
BASE,NECK,DRAGON,EYES=base()-ROAD,cap()-ROAD,dragon(),eyes()
def go(part,ds,dx):
    """ride along the wall: ds levels up, dx half diamonds round"""
    return part.rotate([0,0,math.degrees(dx*W/2/R0)]).translate([0,0,ds*H/2])
def at(q,s,i): s0,i0=SEAT[q]; return go(SHARD[q],s-s0,2*(i-i0)-(s-s0))
def order(t,keys):
    lay,left=w.peel(t,keys); return [k for l in lay for k in l][::-1]
WRONG,K2=w.tilings(P,False); WRONG=[t for t in WRONG if w.peel(t,K2)[1]][0]
def wrong_seats():
    out=[]; used=set()
    for m,k,s0,i0 in WRONG:
        q=[q for q in SEAT if KEYS[q][0]==K2[k][0] and q not in used][0]; used.add(q); out.append((q,s0,i0))
    return out
def false_whole():
    """a wall that is full and takes the neck, turned so that the dragon gets as far as it can. returns shards and stop"""
    best=None
    for t in w.tilings(P,False)[0]:
        if w.peel(t,K2)[1]: continue
        used=set(); put=[]
        for m,k,s0,i0 in t:
            q=[q for q in SEAT if KEYS[q][0]==K2[k][0] and q not in used][0]; used.add(q); put.append((q,s0,i0))
        road=lambda s:any((s-s0,(s%C)) in {(a,(b+i0)%C) for a,b in KEYS[q][1]} for q,s0,i0 in put)
        n=0
        while n<S and road(S-1-n): n+=1
        if n<S and (best is None or n>best[0]): best=(n,put)
    n,put=best; walls=[at(*x) for x in put]
    for k in range(160,-1,-1):
        d=go(DRAGON,k/20,k/20)
        if any(clash(d,x)>3 for x in walls): break
    return walls,(k+1)/20
def checks():
    last=3; rest=[SHARD[q] for q in SHARD if q!=last]; V=lambda a,b:round(clash(a,b),1)
    allp={**SHARD,"base":BASE,"neck":NECK,"dragon":DRAGON}; n=list(allp)
    print("overlap of any two finished parts, worst:",max(V(allp[a],allp[b]) for k,a in enumerate(n) for b in n[k+1:]))
    up_=lambda f:lambda m,t:f(m,t)
    print("last shard, half twist of 90 degrees up the right lean: hits at",sweep(SHARD[last],rest+[BASE],lambda m,t:go(m,3.6*t,3.6*t),60))
    print("last shard, straight up 20 mm: hits at",sweep(SHARD[last],rest+[BASE],lambda m,t:m.translate([0,0,20*t]),40))
    a=np.mean([(2*i-s)*W/2/R0 for s,i in cells(last,*SEAT[last])]); print("last shard, straight out 12 mm: hits at",sweep(SHARD[last],rest+[BASE],lambda m,t:m.translate([12*t*math.cos(a),12*t*math.sin(a),0]),40))
    print("last shard, up the left lean 20 mm: hits at",sweep(SHARD[last],rest+[BASE],lambda m,t:go(m,1.3*t,-1.3*t),40))
    other=list(SHARD.values())+[BASE]
    print("neck, straight up, no dragon: hits at",sweep(NECK,other,lambda m,t:m.translate([0,0,40*t]),40))
    print("neck, straight up, dragon home: hits at",sweep(NECK,[DRAGON],lambda m,t:m.translate([0,0,40*t]),40))
    print("dragon, unscrewed all the way: hits at",sweep(DRAGON,other+[NECK],lambda m,t:go(m,8*t,8*t),80))
    for name,f in (("straight up",lambda m,t:m.translate([0,0,10*t])),("sideways any way",None)):
        if f: print("dragon,",name,": hits at",sweep(DRAGON,other+[NECK],f,40))
        else: print("dragon, pulled sideways in 24 directions, free in:",[d*15 for d in range(24) if sweep(DRAGON,other+[NECK],lambda m,t:m.translate([12*t*math.cos(d*math.pi/12),12*t*math.sin(d*math.pi/12),0]),24) is None])
    ws=wrong_seats(); five=[at(*x) for x in ws if x[0]!=2]; x=[x for x in ws if x[0]==2][0]; p=at(*x)
    print("wrong filling, all six in place, worst overlap:",max(V(a,b) for a in five+[BASE] for b in [p]))
    for nm,dx in (("right lean",1),("left lean",-1),("straight",0)): print("   its last shard leaves by the",nm,": hits at",sweep(p,five+[BASE],lambda m,t:go(m,1.3*t,1.3*t*dx),40))
    for q in SHARD: b=SHARD[q].bounding_box(); print("shard",q,"height",round(b[5]-b[2]),"volume cm3",round(SHARD[q].volume()/1000,1))
    d=DRAGON.bounding_box(); print("dragon size",[round(d[k+3]-d[k]) for k in range(3)]," vase height",round(NECK.bounding_box()[5]),"across",round(2*RO))

# ---------- pictures ----------
TURN=205; DROT=90
tn=lambda q:q.rotate([0,0,TURN])
def flat(q,x,y,turn=0,lean=90):
    a=math.degrees(np.mean([(2*i-s)*W/2/R0 for s,i in cells(q,*SEAT[q])]))
    p=SHARD[q].rotate([0,0,-a-90]).rotate([-lean,0,0]).rotate([0,0,turn]); b=p.bounding_box()
    return p.translate([x-(b[0]+b[3])/2,y-(b[1]+b[4])/2,-b[2]])
POS={4:(-98,-6,14),5:(104,-2,-14),1:(-60,-62,18),0:(-2,-76,-8),2:(58,-60,-20),3:(-8,62,10)}
def start():
    o=[(tn(BASE),"white"),(tn(NECK).translate([-60,66,-NECK.bounding_box()[2]]),"white")]+[(flat(q,*POS[q]),"blue") for q in SHARD]
    lie=lambda m:m.translate([0,0,-95]).rotate([0,0,DROT]).rotate([0,84,0]).rotate([0,0,-8]); low=lie(DRAGON).bounding_box()[2]
    g=lambda m:lie(m).translate([30,92,-low]); return o+[(g(DRAGON),"yellow"),(g(EYES),"black")]
def win(): return [(tn(BASE),"white"),(tn(NECK),"white"),(tn(DRAGON),"yellow"),(tn(EYES),"black")]+[(tn(p),"blue") for p in SHARD.values()]
def how():
    face=lambda q,t:-90-math.degrees(np.mean([(2*i-s)*W/2/R0 for s,i in cells(q,*t)]))
    last=3; r=face(last,SEAT[last])-15; R=lambda m:m.rotate([0,0,r])
    f1=[(R(BASE),"white")]+[(R(SHARD[q]),"blue") for q in SHARD if q!=last]+[(R(go(SHARD[last],1.9,1.9)),"green")]
    ws=wrong_seats(); x=[x for x in ws if x[0]==2][0]; r2=face(2,x[1:]); R2=lambda m:m.rotate([0,0,r2])
    f2=[(R2(BASE),"white")]+[(R2(at(*y)),"blue") for y in ws if y[0]!=2]+[(R2(go(at(*x),2.6,0)),"red")]
    fw,st=false_whole(); print("in the wrong but full wall the dragon stops",st,"of",S+2,"steps above home")
    f3=[(tn(BASE),"white"),(tn(NECK),"white"),(tn(go(DRAGON,st,st)),"yellow"),(tn(go(EYES,st,st)),"black")]+[(tn(p),"blue") for p in fw]
    return [f1,f2,f3,win()]
if __name__=="__main__":
    a=sys.argv[1:]
    if "check" in a: checks()
    else:
        k=dict(draft="draft" in a)
        pair("pair.png",start(),win(),tilt=32,yaw=0,zoom=1.06,**k); film("how.png",how(),tilt=20,yaw=0,zoom=1.04,**k)
