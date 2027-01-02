"""True parts of the penguin, in mm. Flat frame: x right, y up the body, z towards the viewer. Bottom arc is centred on (0,0)."""
from solve import *
from sketch import *
GTOP=49.; C=19.; D=34.; R=71.; r=38.; HY=82.; YB=-2.5; SEAT=.7; T=1.6; WALL=1.2; RHO=1.2e-3   # g per cubic mm, PLA printed solid
LH=20.                                                                                 # height of a light block
def xy(x,y): return ((x-W/2)*C,(H/2-y)*C+YB)                                           # corner of cell (x,y) from the top left
def region():
    a=[rect2(*(lambda p,q:(p[0],q[1],q[0],p[1]))(xy(x,y),xy(x+1,y+1))) for y in range(H) for x in range(W) if (x,y) not in BAD]
    x0,y0=xy(2,H); return unary_union(a+[rect2(x0,y0-SEAT*C,x0+2*C,y0+1)]).buffer(.01)
OUT=unary_union([disc2(R),affinity.translate(disc2(r),0,HY)]).convex_hull
BELLY=region().buffer(.3,join_style=2)
POSTS=[xy(x,y) for x in range(1,W) for y in range(1,H) if not {(x,y),(x-1,y),(x,y-1),(x-1,y-1)}&BAD]
def post(p): return join(rod(2,5),rod(2,2,32,4).translate([0,0,2.6]),rod(4,.6).translate([0,0,4.6])).translate([p[0],p[1],T-.01])
TOP=rect2(xy(1,0)[0]-3,xy(1,0)[1]-4.5,xy(5,0)[0]+3,xy(1,0)[1]+6)      # the side where the blocks go in: its wall belongs to the shell
def edge(z0,h,cut):
    """A wall round the belly whose inner lip reaches over the feet of the blocks, like half a mushroom."""
    lip=[solid2(BELLY.buffer(1.6,join_style=2)-BELLY.buffer(-k,join_style=2),a-b,T+b) for k,b,a in((1.3,2.6,3.2),(2.3,3.2,3.9),(3.3,3.9,4.6),(4.3,4.6,5.2))]
    w=join([solid2(BELLY.buffer(1.6,join_style=2)-BELLY,h,z0)]+lip); k=solid2(TOP,D+5,T-1)
    return w^k if cut else w-k
def plate():
    o=OUT.buffer(-WALL-.15); hole=(o.buffer(-7)-BELLY.buffer(6)).intersection(rect2(-99,xy(0,0)[1]+6,99,999)).buffer(-2).buffer(2)      # open behind the head, to keep the head light
    return join([solid2(o-hole,T),edge(T-.01,8,False)]+[post(p) for p in POSTS])
def shell():
    return join(solid2(OUT-OUT.buffer(-WALL),D),solid2(OUT-BELLY,T,D-T),solid2(BELLY.buffer(WALL,join_style=2)-BELLY,6,D-6),edge(T+2.6,D-T-2.6,True))
def block(t):
    """Block with its lower left corner at 0,0. Square feet run between the mushroom posts, which hold them down."""
    w,h=SIZE[t]; X,Y=w*C-.7,h*C-.7; top=GTOP if t=="G" else T+.3+LH; z0=T+.3
    f=[]
    for i in range(w):
        for j in range(h):
            c=[(i+.5)*C,(j+.5)*C]
            f.append(join(box(C-4.8,C-4.8,2.1),box(C-9,C-9,4)).translate([*c,z0]))
            f.append(solid2(rounded(C-9,C-9,.5),2.2,0).translate([*c,z0+2]))
    b=z0+5.7
    s=solid2(rounded(X,Y,3),top-b-1.2,b)+solid2(rounded(X-2.4,Y-2.4,2),top-b,b)
    if t!="G": s=s-solid2(rounded(X-2.4,Y-2.4,2),top-b-2.4,b+1.2)-solid2(rounded(X-9,Y-9,2),2,top-.6)     # a hollow box with a shallow dish in its face
    return join(f)+s.translate([w*C/2,h*C/2,0])
BLK={t:block(t) for t in "Ghv"}
def place(t,p,drop=0):
    x,y=xy(p[0],p[1]+SIZE[t][1]); return BLK[t].translate([x,y-drop*C,0])
def decor():
    f=unary_union([affinity.translate(disc2(15),s*13,HY+6) for s in(-1,1)]+[affinity.translate(affinity.scale(disc2(19),1,.6),0,HY-5)]).buffer(2).buffer(-2)
    d=[(solid2(f,1.2,D-.01),"white"),(solid2(disc2(R-7).intersection(OUT.buffer(-7)).union(BELLY.buffer(3,join_style=1).intersection(OUT.buffer(-2)))-f.buffer(3)-BELLY,1.2,D-.01),"white")]
    for s in(-1,1):
        d.append((rod(4.6,1.6).translate([s*13,HY+8,D+1]),"black"))
        ft=unary_union([affinity.translate(affinity.scale(disc2(7.5),.8,1.6),s*37+k*9,-R+17-abs(k)*1.5+k*s*3) for k in(-1,0,1)]).buffer(1)
        d.append((solid2(ft,5,D-.01),"orange"))
    d.append((solid2(Polygon([(-9,0),(9,0),(0,-13)]).buffer(1.5),9,0,top=.55).translate([0,HY+3,D+.9]),"orange"))
    return d
def cm(parts):
    """mass in g and centre (x,y)"""
    m=0;X=0;Y=0
    for s in parts:
        g=s.to_mesh(); v=np.asarray(g.vert_properties)[:,:3].astype(float); f=np.asarray(g.tri_verts); a,b,c=v[f[:,0]],v[f[:,1]],v[f[:,2]]
        V=np.einsum("ij,ij->i",a,np.cross(b,c))/6; q=(a+b+c)/4; m+=V.sum(); X+=(V*q[:,0]).sum(); Y+=(V*q[:,1]).sum()
    return m*RHO,X/m,Y/m
FIX=cm([plate(),shell()]+[s for s,_ in decor()])
BC={t:cm([BLK[t]]) for t in BLK}
def weight(s):
    m,X,Y=FIX[0],FIX[0]*FIX[1],FIX[0]*FIX[2]
    for t,p in s:
        q=xy(p[0],p[1]+SIZE[t][1]); d=SEAT*C if (t,p)==("G",(2,3)) else 0
        m+=BC[t][0]; X+=BC[t][0]*(q[0]+BC[t][1]); Y+=BC[t][0]*(q[1]+BC[t][2]-d)
    return m,X/m,Y/m
def rests(s):
    """Angles (degrees, anticlockwise from upright) at which the body lies still. It rolls on two arcs and the straight sides between them,
    so the height of its centre of weight is known exactly. The low points of that height are the resting places."""
    _,gx,gy=weight(s); a=np.radians(np.arange(-1800,1800)/10)
    h=np.maximum(R,r-HY*np.cos(a))+gx*np.sin(a)+gy*np.cos(a)
    return [round(float(np.degrees(a[i])),1) for i in range(len(a)) if h[i]<h[i-1] and h[i]<=h[(i+1)%len(a)]]

def up(a): return a.rotate([90,0,0])
def lay(parts,ang):
    """Roll by ang degrees and set down on the table."""
    a=math.radians(ang); low=-max(R,r-HY*math.cos(a)); return [(up(p.rotate([0,0,ang])).translate([0,0,-low]),c) for p,c in parts]
HEART=heart2(20)
def scene(s,gold="yellow",light="#7cc3ea",hold=None):
    """Every part in place. hold=(t,p,dx,dy) shows a block part of the way."""
    q=[(plate(),"navy"),(shell(),"navy")]+decor()
    for t,p in s:
        m=place(t,p,SEAT if (t,p)==("G",(2,3)) else 0)
        if hold and (t,p)==hold[:2]: m=m.translate([hold[2],hold[3],0])
        if t=="G":
            b=m.bounding_box(); cx,cy=(b[0]+b[3])/2,(b[1]+b[4])/2
            m=m-solid2(HEART.buffer(.3),3,GTOP-1.8).translate([cx,cy,0]); q.append((solid2(HEART,2.6,GTOP-1.8).translate([cx,cy,0]),"red"))
        q.append((m,gold if t=="G" else light))
    return q
