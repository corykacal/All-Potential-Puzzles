# Shapes of the five dragons, their posts, the egg and the floor. Sizes in mm.
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import *
EGG,NEST,N=13.5,24,5
COL=["red","orange","teal","blue","purple"]
def discs(d):
    nl,k1,k2,ta,tl,tk=d; r=math.radians; o=[(0,0,9.0)]; a=x=y=0
    for i in range(9):
        a+=r((k1 if i<4 else k2)/9*2); x+=nl/9*math.cos(a); y+=nl/9*math.sin(a); o.append((x,y,6.8-1.3*i/8))
    a+=r(k2/9*2); o+=[(x+3*math.cos(a),y+3*math.sin(a),7.5),(x+10*math.cos(a),y+10*math.sin(a),5.0)]
    head=(x+3*math.cos(a),y+3*math.sin(a),a); a=r(ta); x=y=0
    for i in range(9):
        a+=r(tk/9); x+=tl/9*math.cos(a); y+=tl/9*math.sin(a); o.append((x,y,6.5-3.7*i/8))
    o.append((x+3*math.cos(a),y+3*math.sin(a),4.6)); return o,head,(x,y,a)
def hull2(a,b): return unary_union([Point(a[0],a[1]).buffer(a[2],24),Point(b[0],b[1]).buffer(b[2],24)]).convex_hull
def outline(d):
    o,h,t=discs(d); c=o[:12]; e=[o[0]]+o[12:21]
    spade=unary_union([hull2((t[0],t[1],2.8),(t[0]+5*math.cos(t[2]),t[1]+5*math.sin(t[2]),1.2)),
      Polygon([(t[0]+x*math.cos(t[2])-y*math.sin(t[2]),t[1]+x*math.sin(t[2])+y*math.cos(t[2])) for x,y in [(7.3,0),(1.2,4.2),(-0.5,3.0),(-0.5,-3.0),(1.2,-4.2)]])])
    return unary_union([hull2(c[i],c[i+1]) for i in range(11)]+[hull2(e[i],e[i+1]) for i in range(9)]+[spade])
def bevel(shape,h,z=0,c=2.5,n=4):
    s=[solid2(shape,h-c,z)]
    for k in range(n):
        s.append(solid2(shape.buffer(-c*(1-math.cos((k+.5)/n*math.pi/2))),c/n+.01,z+h-c+c*k/n))
    return join(s)
T=9.0      # thickness of a dragon
def dragon(d,col):
    o,(hx,hy,ha),(tx,ty,ta)=discs(d); body=bevel(outline(d),T)
    body=body-rod(4.4,T+2).translate([0,0,-1])-rod(7.2,4,48).translate([0,0,T-2.4])
    spikes=[]
    for c in o[2:9]+o[13:20]:
        spikes.append(rod(c[2]*.36,3.2,4,.3).translate([c[0],c[1],T-.2]))
    deg=math.degrees(ha); place=lambda m:m.rotate([0,0,deg]).translate([hx,hy,0])
    brow=place((ball(6.6,40).scale([1,1,.62]).translate([-.5,0,T-.3]))+(ball(4.3,32).scale([1.3,1,.6]).translate([7,0,T-1.2])))
    horns=place(join([sweep_tube([(-2,s*3.2,T+2.8),(-7,s*4.4,T+4.6),(-12,s*4.2,T+5.4)],1.15,12) for s in (1,-1)]))
    eyes=place(join([ball(1.9,24).translate([3.2,s*3.7,T+2.4]) for s in (1,-1)]))
    pup=place(join([ball(1.1,20).translate([4.3,s*4.3,T+2.9]) for s in (1,-1)]))
    return [(join([body,brow]),col),(join(spikes+[horns]),"#f3e3b0"),(eyes,"#fff6c8"),(pup,"black")]
def egg():
    prof=[(0,0)]+[(EGG*1.0*math.sin(t)*(1+.0*t),21-(21)*math.cos(t) if t<math.pi/2 else 21-27*math.cos(t)) for t in np.linspace(.02,math.pi,40)]
    e=revolve2(prof)
    spots=join([ball(r).translate([(EGG+.1)*math.cos(a)*math.sin(p),(EGG+.1)*math.sin(a)*math.sin(p),21-27*math.cos(p) if p>math.pi/2 else 21-21*math.cos(p)]) for a,p,r in
      [(-.9,2.0,2.6),(-2.0,1.75,2.0),(-1.6,2.45,2.2),(.4,2.2,2.4),(-2.6,2.3,1.7),(-.2,1.6,1.6),(-1.35,1.45,1.5),(1.8,2.1,2.2),(3,2,2)]])^revolve2([(r*1.03 if r else 0,(z-21)*1.02+21) for r,z in prof])
    nest=join([sweep_tube([(18*math.cos(a+f)+4.2*math.cos(3*a+g)*.5,18*math.sin(a+f)+4.2*math.sin(3*a+g)*.5,2.4+1.0*math.sin(5*a+g)) for a in np.linspace(0,2*math.pi,40)],1.9,8) for f,g in [(0,0),(1,2),(2,4),(3,1)]]+[tube(NEST,10,2.6)])
    return [(e,"#f7ead0"),(spots,"#d98b3a"),(nest,"yellow")]
def spin(part,i,deg,R,z):
    a=math.radians(90+72*i); return part.rotate([0,0,deg]).translate([R*math.cos(a),R*math.sin(a),z])
FLOOR=12
def floor(R):
    rim=disc2(R+12); f=bevel(rim,FLOOR,0,2.5)-rod(NEST+.6,10,96).translate([0,0,FLOOR-4.2])
    return f
def posts(R,deg=None):
    p=rod(4,T+3)+rod(6.6,2.2,48).translate([0,0,T-2.0+.0])
    return join([spin(p,i,0,R,FLOOR) for i in range(N)])
def scene(shapes,angles,R,away=None):
    S=[(floor(R),"navy"),(posts(R),"grey")]
    for i in range(N):
        S+=[(spin(m,i,angles[i],R,FLOOR+.4),c) for m,c in dragon(shapes[i],COL[i])]
    for m,c in egg(): S.append((m.translate([0,0,FLOOR-4]) if away is None else m.translate(away),c))
    return S
