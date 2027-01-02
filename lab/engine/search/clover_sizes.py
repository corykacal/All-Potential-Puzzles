# Clover. Rotor radius and slack for a chosen foot. Run: python clover_sizes.py
# CLOVER with leaves that are perfect circles: rotor radius R, three 120-degree arcs of radius rho=R tan30, leaf arcs 240 degrees of the same circle.
# CROWN: rounded rectangle with a 4-cell straight lying on a turntable diameter.
import math
def circ_arc_len(p,rho): return 2*rho*math.asin(p/(2*rho))
def walk(segs):  # segs: list of (radius signed by turn direction, angle); returns function at(u)->(x,y) built by integration
    out=[]; x=y=0.0; th=0.0; u=0.0
    for r,a in segs:
        L=abs(r)*a; out.append((u,L,x,y,th,r)); k=1/r; th2=th+L*k; x+= (math.sin(th2)-math.sin(th))/k; y+= -(math.cos(th2)-math.cos(th))/k; th=th2; u+=L
    return out,u,(x,y,th)
def at(out,L,u):
    u%=L
    for s in reversed(out):
        if u>=s[0]-1e-12:
            d=u-s[0]; k=1/s[5]; th=s[4]+d*k; return s[2]+(math.sin(th)-math.sin(s[4]))/k, s[3]-(math.cos(th)-math.cos(s[4]))/k
def chain(out,L,N,p,u0):
    u=u0
    for _ in range(N):
        x=at(out,L,u); lo,hi=u+0.9*p,u+1.3*p
        for _ in range(50):
            m=(lo+hi)/2; y=at(out,L,m)
            if math.hypot(x[0]-y[0],x[1]-y[1])<p: lo=m
            else: hi=m
        u=lo
    return u-u0
for foot in (13.7,):
    for rho in (13.9,14.0,14.1,14.2):
        R=rho/math.tan(math.radians(30)); D=math.radians
        leaf=[(rho,2*math.pi)]; big=[(rho,D(240)),(-rho,D(120)),(rho,D(240)),(-rho,D(120)),(rho,D(240)),(-rho,D(120))]
        o1,L1,e1=walk(leaf); o2,L2,e2=walk(big)
        # big loop must close: turning 3*(240-120)=360
        sl1=[L1-chain(o1,L1,6,foot,L1*i/24) for i in range(4)]
        half=circ_arc_len(foot,rho)/2; sl2=[L2-chain(o2,L2,18,foot,circ_arc_len(foot,rho)*i/16) for i in range(17)]
        # inside rotor: peg centre distance from rotor centre + foot radius vs R
        dist=math.hypot(2/math.sqrt(3)*R-rho*math.cos(D(30)),rho*math.sin(D(30)))
        print(f'foot {foot} rho {rho}: rotor R {R:.1f} closes {math.hypot(e2[0],e2[1]):.3f}; leaf slack {min(sl1):.2f}..{max(sl1):.2f}; big loop slack {min(sl2):.2f}..{max(sl2):.2f} mm over 18 pegs; registered foot inside rotor edge by {R-dist-foot/2:.2f}; hub island dia {2*(rho-7.2):.1f}; board about {2*(2/math.sqrt(3)*R+rho+10):.0f} mm')
