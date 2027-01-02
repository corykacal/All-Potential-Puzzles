"""Shapes for the egg and its dragon. Sizes in mm."""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import *
R=50.0                      # radius of the round shell
PITCH=15.0                  # degrees between two pins of the dragon
def sph(lon,lat,r=1.0):
    a,b=math.radians(lon),math.radians(lat)
    return r*np.array([math.cos(b)*math.cos(a),math.cos(b)*math.sin(a),math.sin(b)])
def unit(v): v=np.asarray(v,float); return v/np.linalg.norm(v)
def frame(x,z,o):
    """3x4 matrix: local x forward, z out of the shell, origin o."""
    z=unit(z); x=np.asarray(x,float); x=unit(x-z*(x@z)); y=np.cross(z,x)
    return np.c_[x,y,z,np.asarray(o,float)]
def put(m,x,z,o): return m.transform(frame(x,z,o))
def egg_ball(r,sx,sy,sz,n=40): return Manifold.sphere(r,n).scale([sx,sy,sz])
def blob(pts,n=20):
    return Manifold.batch_hull([Manifold.sphere(r,n).translate([x,y,z]) for x,y,z,r in pts])

def segment(w,l,h,fin,lift=1.2):
    """One body link, pins at x=-l/2 and l/2. Returns (scales, fin)."""
    a,b=-l/2-2.2,l/2+1.0
    body=blob([(a,0,lift+1.6,1.4),(a+3,w*.42,lift+1.4,1.3),(a+3,-w*.42,lift+1.4,1.3),(b,w*.33,lift+1.4,1.3),(b,-w*.33,lift+1.4,1.3),
               (b-1,0,h*.72,2.0),(a+2.5,0,h-1.6,2.0)])
    f=None
    if fin>0:
        p=Polygon([(-l*.36,0),(l*.30,0),(-l*.10,fin*.55),(-l*.42,fin)]).buffer(.5,8)
        f=solid2(p,2.2,-1.1).rotate([90,0,0]).translate([0,0,h-1.4])
    return body,f
def head(s=1.0):
    """Head with its pin at x=0, nose to +x. Returns dict colour->solid."""
    skull=blob([(-4,0,6.2,4.4),(-3,5.6,4.8,2.6),(-3,-5.6,4.8,2.6),(6,0,6.6,4.2),(6,4.2,4.4,2.6),(6,-4.2,4.4,2.6)],28)
    snout=blob([(6,0,5.8,3.8),(7,3.6,3.8,2.3),(7,-3.6,3.8,2.3),(17,2.1,4.0,2.2),(17,-2.1,4.0,2.2),(17.5,0,4.6,2.2)],28)
    nost=blob([(17.2,2.0,5.9,1.25),(15.2,2.2,5.7,1.1)])+blob([(17.2,-2.0,5.9,1.25),(15.2,-2.2,5.7,1.1)])
    brow=blob([(2.5,3.9,9.6,1.5),(8.6,4.3,7.6,1.2),(-3,5.0,9.6,1.6)])+blob([(2.5,-3.9,9.6,1.5),(8.6,-4.3,7.6,1.2),(-3,-5.0,9.6,1.6)])
    jaw=solid2(Polygon([(2,-9),(22,-9),(22,9),(2,9)]),.9,2.9)
    sk=(skull+snout+nost+brow)-jaw.translate([4,0,0])
    horns=join([sweep_tube([(-3,sg*4.6,9),(-8,sg*6.4,11.2),(-13,sg*7.4,12.0)],1.9,14)+blob([(-13,sg*7.4,12.0,1.9),(-19,sg*7.0,11.4,.6)]) for sg in (1,-1)])
    chk=join([blob([(-3,sg*6.6,4.6,1.6),(-10,sg*9.6,4.2,.6)])+blob([(-1,sg*6.4,3.2,1.3),(-6.5,sg*9.6,2.4,.6)]) for sg in (1,-1)])
    eye=join([Manifold.sphere(2.0,24).translate([5.6,sg*5.15,6.6]) for sg in (1,-1)])
    pup=join([Manifold.sphere(1.05,20).scale([.75,1,1.25]).translate([6.6,sg*6.5,6.75]) for sg in (1,-1)])
    return dict(body=(sk+chk).scale([s]*3),horn=horns.scale([s]*3),eye=eye.scale([s]*3),pup=pup.scale([s]*3))
def tail_tip(s=1.0):
    """Last link behind the last pin, pointing to -x."""
    t=blob([(1,0,3.0,1.9),(-9,0,2.8,1.2)])
    sp=Polygon([(-7,0),(-10,5.2),(-20,0),(-10,-5.2)]).buffer(.7,8)
    return (t+solid2(sp,2.6,1.6)).scale([s]*3)
def dragon(pins,normals,body="red",horn="yellow",fins=True,tilt=None):
    """pins run from tail to head. Returns coloured parts."""
    n=len(pins); red=[];yel=[];white=[];blk=[]
    for k in range(n-1):
        o=(pins[k]+pins[k+1])/2; z=normals[k]+normals[k+1]; x=pins[k+1]-pins[k]; l=np.linalg.norm(x)
        t=(k+.5)/(n-1)                          # 0 at the tail
        w=6.2+7.8*min(1,t*1.9) if t<.8 else 14-1.6*(t-.8)/.2
        h=4.6+4.0*min(1,t*1.9); fin=3.2+2.6*min(1,t*1.8)
        b,f=segment(w,l,h,fin if k<n-2 else 0)
        red.append(put(b,x,z,o)); 
        if f is not None: yel.append(put(f,x,z,o))
    x=pins[-1]-pins[-2]; H=head()
    red.append(put(H["body"],x,normals[-1],pins[-1])); yel.append(put(H["horn"],x,normals[-1],pins[-1]))
    white.append(put(H["eye"],x,normals[-1],pins[-1])); blk.append(put(H["pup"],x,normals[-1],pins[-1]))
    yel.append(put(tail_tip(),pins[1]-pins[0],normals[0],pins[0]))
    return [(join(red),body),(join(yel),horn),(join(white),"white"),(join(blk),"black")]
