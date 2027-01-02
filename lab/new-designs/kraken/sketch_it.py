"""Draws the kraken at true size and checks the contacts with solids. python3 sketch_it.py [draft|final|check]"""
import sys; sys.path.insert(0, __import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import *
from solve import *
LOW, UNDER, TOP = 7.0, 7.8, 12.5          # height of a low arm, underside and top of an arch
DECK = 9.0                                # thickness of the sea board
HX, HY, HR = 6, 76, 23
def ease(x): x=max(0,min(1,x)); return x*x*(3-2*x)
def xsec(w,h,z):
    a=np.linspace(0,math.pi,11); return [(w/2*math.cos(t),z+h*.3+h*.7*math.sin(t)**.8) for t in a]+[(-w/2+.6,z),(w/2-.6,z)]
def arm(B):
    "arm with its head at angle 0 and the rest behind it, circle centre at the origin"
    _,_,R,L,_,q=B; k=R/deg; LL=L*k; n=int(LL/2.2); rings=[]
    s_=sorted(set([LL*i/n for i in range(n+1)]+([q-CLR-RAMP,q-CLR,q+CLR,q+CLR+RAMP] if q else [])))
    for s in s_:
        u=abs(s-q) if q else 99; up=ease((CLR+RAMP-u)/RAMP) if u>CLR else 1
        lin=max(0,min(1,(CLR+RAMP-u)/RAMP))
        w=W-3.2*ease((s-LL*.55)/(LL*.45)); z=UNDER*lin; h=(LOW-1.6*ease((s-LL*.5)/(LL*.5)))*(1-up)+(TOP-UNDER)*up
        a=-s/k/deg; rings.append([((R+v)*math.cos(a),(R+v)*math.sin(a),y) for v,y in xsec(w,h,z)])
    body=join([Manifold.hull_points(np.array(p+r)) for p,r in zip(rings,rings[1:])])
    pts=[]                                              # the curled head rises out of the front end and is the grip
    for i in range(27):
        t=i/26; g=math.radians(-90+330*t); r=8.2*(1-.5*t); cz=11.5
        f=-6.5+r*math.cos(g); z=cz+r*math.sin(g)
        a=f/R; pts.append((R*math.cos(a),R*math.sin(a),z+1,4.6*(1-.5*t)))
    curl=join([Manifold.batch_hull([ball(p[3],20).translate(p[:3]),ball(r[3],20).translate(r[:3])]) for p,r in zip(pts,pts[1:])]).trim_by_plane([0,0,1],0)
    return body+curl
def feet(B):
    _,_,R,L,_,q=B; k=R/deg; LL=L*k; free=[7]+([q+CLR+RAMP+7,LL-7] if q else [LL/2,LL-7])
    ring=revolve2([(R-2.5,1),(R-2.5,-3.2),(R-4.5,-5.2),(R-4.5,-5.7),(R+4.5,-5.7),(R+4.5,-5.2),(R+2.5,-3.2),(R+2.5,1)])
    out=Manifold()
    for s in free:
        a0,a1=[-(s+z)/R for z in(-6,6)]; w=Polygon([(0,0)]+[(99*math.cos(a),99*math.sin(a)) for a in np.linspace(a1,a0,6)]); out+=ring^solid2(w,20,-10)
    return out
def sea():
    b=revolve2([(0,-DECK),(RB-3,-DECK),(RB,-DECK+3),(RB,-1.2),(RB-1.2,0),(0,0)],200)
    for x,y,R,*_ in BOARD:
        b-=revolve2([(R-2.9,1),(R-2.9,-3),(R-4.9,-5),(R-4.9,-6),(R+4.9,-6),(R+4.9,-5),(R+2.9,-3),(R+2.9,1)],120).translate([x,y,0])
    t=Manifold.extrude(CrossSection([np.array([(-2.9,1),(-2.9,-3),(-4.9,-5),(-4.9,-6),(4.9,-6),(4.9,-5),(2.9,-3),(2.9,1)])[::-1] if 0 else np.array([(-4.9,-6),(4.9,-6),(4.9,-5),(2.9,-3),(2.9,1),(-2.9,1),(-2.9,-3),(-4.9,-5)])]),YT+RB+6)
    return b-t.rotate([90,0,0]).translate([0,YT,0])
def ship():
    L,Bm=LS,WS; t=np.linspace(0,1,40)
    half=[(-L/2+L*u,Bm/2*(1-max(0,(u-.66)/.34)**2.4)*(.9+.1*min(1,u*5))) for u in t]; o=Polygon(half+[(x,-y) for x,y in half[::-1]]).buffer(0)
    lo=affinity.scale(o,.93,.8)
    hull=Manifold.hull_points(np.array([(x,y,0.3) for x,y in lo.exterior.coords]+[(x,y,7) for x,y in o.exterior.coords]))+solid2(o,2.6,7)-solid2(o.buffer(-1.5),3,8.3)
    cas=o.intersection(rect2(-L/2,-B2,-L/2+12,B2)) if (B2:=Bm) else 0
    hull+=solid2(cas,7,7)-solid2(cas.buffer(-1.5),3,12.3)
    hull+=Manifold.batch_hull([ball(1.3,16).translate([L/2-5,0,9]),ball(.9,16).translate([L/2-1.2,0,14.5])])
    keel=Manifold()
    for x in(-14,10): keel+=box(12,5,6).translate([x,0,-4.5])+Manifold.hull_points(np.array([(x+a,b,c) for a in(-6,6) for b,c in((-4.5,-5.7),(4.5,-5.7),(-4.5,-5.2),(4.5,-5.2),(-2.5,-3.2),(2.5,-3.2))]))
    sail=Manifold(); mast=Manifold()
    for x,z,hh,ww in((-7,13,13,21),(-7,27.5,9.5,16),(9,12,12,18),(9,25.5,8,13)):
        g=np.linspace(-1,1,13); arc=[(x+1.2+4*(1-v*v),ww/2*v) for v in g]; sail+=solid2(LineString(arc).buffer(.8),hh,z)
    for x,h in((-7,42),(9,38)): mast+=rod(1.5,h-7,20).translate([x,0,7])
    mast+=solid2(Polygon([(-7,0),(-16,2.6),(-16,-2.6)]).buffer(.3),.1,0) if 0 else Manifold()
    flag=Manifold.extrude(CrossSection([np.array([(-7,37),(-7,42),(-17,39.5)])[::-1]]),1.2).rotate([90,0,0]).translate([0,.6,0])
    return hull+keel,sail,mast+flag
def kraken():
    h=HR; m=Manifold.batch_hull([ball(h,72).scale([1,.96,1.02]).translate([0,0,h*.62]),ball(h*.72,64).translate([0,h*.05,h*1.15])])+ball(h*1.1,64).scale([1,.9,.42])
    m=m.trim_by_plane([0,0,1],0); w=Manifold();p=Manifold()
    for s in(-1,1):
        e=ball(6.6,40).translate([s*h*.46,-h*.74,h*.74]); w+=e; p+=ball(4.3,32).scale([.55,1,1.15]).translate([s*h*.46-s*.6,-h*.74-3.4,h*.74])
        brow=Manifold.batch_hull([ball(3.4,24).translate([s*h*.14,-h*.93,h*.92]),ball(3.6,24).translate([s*h*.72,-h*.70,h*1.16])]); m+=brow
    return [(q.translate([HX,HY,0]),c) for q,c in((m,"red"),(w,"white"),(p,"black"))]
SEA,ARMS,FEET,SHIP,HEADS=sea(),[arm(b) for b in BOARD],[feet(b) for b in BOARD],ship(),kraken()
def put(m,i,t): return m.rotate([0,0,t]).translate([BOARD[i][0],BOARD[i][1],0])
def scene(angles,y,out=False):
    s=[(SEA,"navy")]+HEADS
    for i,t in enumerate(angles): s+=[(put(ARMS[i]+FEET[i],i,t),"red")]
    for m,c in zip(SHIP,("yellow","white","brown")): s.append((m.rotate([0,0,-90]).translate([0,y,-3.0 if out else 0]),c))
    return s
def route():
    b=Board(); st=b.start(); r=explore(st,b.moves,b.won); s=st; out=[s]
    for l in r["route"]: s=next(n for k,n in b.moves(s) if k==l); out.append(s)
    return b,r,out
def at(b,s): return [b.mid[i][s[i]] for i in range(b.N)]
if __name__=="__main__":
    mode=sys.argv[1] if len(sys.argv)>1 else "draft"; b,r,S=route()
    if mode in("draft","final"):
        start=at(b,S[0]); y0=b.mid[5][0]; end=at(b,S[-1])
        pair("pair.png" if mode=="final" else "draft.png",scene(start,y0),scene(end,-148,True),draft=mode=="draft",tilt=46,yaw=-16)
    if mode=="check":
        full=[a+f for a,f in zip(ARMS,FEET)]; hull=(SHIP[0]+SHIP[1]+SHIP[2]).rotate([0,0,-90])
        pose=lambda i,k: put(full[i],i,b.mid[i][k]) if i<5 else hull.translate([0,b.mid[5][k],0])
        P=[[pose(i,k) for k in range(len(b.stops[i]))] for i in range(6)]
        for i in range(5):
            w=max(clash(p,SEA) for p in P[i]); h=max(clash(p,HEADS[0][0]) for p in P[i]); print("arm",i+1,"against board %.2f, against head %.2f"%(w,h))
        print("ship against board %.2f"%max(clash(p,SEA) for p in P[5]))
        bad=0;n=0
        for i in range(6):
            for j in range(i+1,6):
                vis={i,j}
                for p in range(len(P[i])):
                    for q in range(len(P[j])):
                        v=clash(P[i][p],P[j][q]); ok=b.pair[i,p,j,q][0]; n+=1
                        if ok!=(v<1): bad+=1; print("differs: parts",i+1,j+1,"stops",p,q,"model","free" if ok else "blocked","overlap %.1f"%v)
        print("pairs of stops compared",n,"differences",bad)
