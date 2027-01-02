"""Kraken: five arms turn on overlapping circles, a ship slides along x=0. Finds the shortest play and measures the board.
A move slides one part any distance. Run: python3 solve.py"""
import sys, math; sys.path.insert(0, __import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import explore, careless
RB, W, WS, LS, YT = 104, 10., 15., 46., 40.          # board radius, arm width, ship width and length, top end of the channel
HEAD, CLR, RAMP = 11., 10.5, 8.                      # mm of arm: curled head, half clear span of the arch, one ramp
# centre x, y, radius, arm length in degrees, head angle at the start, arch centre in mm behind the head
BOARD = [(54.46,-21.13,34.49,210.53,351.02,48.38),(-32.18,4.97,41.57,150.81,345.58,73.48),(-51.16,-34.49,28.64,143.90,191.99,30.69),
         (57.77,11.09,31.01,210.03,161.93,65.71),(26.56,-60.69,28.75,196.76,209.59,57.36)]
deg = 180/math.pi
def crossings(B, ws=WS, grow=0.0):
    xs, N, w = [], len(B), W+grow
    for i,(x,y,R,*_) in enumerate(B):
        for j in range(i+1, N):
            X,Y,S = B[j][:3]; dx,dy = X-x,Y-y; d = math.hypot(dx,dy)
            if d >= R+S: continue
            a = (d*d+R*R-S*S)/2/d; h = math.sqrt(R*R-a*a)
            for s in (-1,1):
                px,py = x+a*dx/d-s*h*dy/d, y+a*dy/d+s*h*dx/d
                u,v = math.atan2(py-y,px-x), math.atan2(py-Y,px-X); sn,cs = abs(math.sin(u-v)),abs(math.cos(u-v)); hw=(w/2+w/2*cs)/sn
                xs.append((i,j,u*deg%360,v*deg%360,hw/R*deg,hw/S*deg,(px,py)))
        if abs(x) < R:
            for s in (-1,1):
                py = y+s*math.sqrt(R*R-x*x)
                if py > YT: continue
                u = math.atan2(py-y,-x); sn,cs = abs(math.cos(u)),abs(math.sin(u))
                xs.append((i,N,u*deg%360,py,((ws+grow)/2+w/2*cs)/sn/R*deg,(w/2+(ws+grow)/2*cs)/sn,(0,py)))
    return xs
def status(arm, t, al, h, grow=0.0):
    "0 nothing over the crossing, 1 low arm, 2 tall part, 3 arch"
    R,L,q = arm[2],arm[3],arm[5]; k=R/deg; s=((t-al)%360)*k; H=h*k; full=360*k; c=CLR-grow/2
    hit = lambda a,b: any(s+z*full+H>a and s+z*full-H<b for z in (-1,0,1))
    if not hit(0,L*k): return 0
    if q and any(s+z*full-H>=q-c-1e-9 and s+z*full+H<=q+c+1e-9 for z in (-1,0,1)): return 3
    return 2 if hit(0,HEAD) or (q and hit(q-c-RAMP,q+c+RAMP)) else 1
fine = lambda a,b: not a or not b or (a,b) in ((1,3),(3,1))
class Board:
    def __init__(s, B=BOARD, skip=(), grow=0.0, noarch=False):
        s.B=B=[b[:5]+((0,) if noarch else b[5:]) for b in B]; s.N=N=len(B); s.xs=xs=crossings(B,grow=grow); s.stops=[]; s.via=[]; s.mid=[]; s.span=[]
        for i in range(N+1):
            ev=[]; cells=[]
            if i<N:
                k=B[i][2]/deg
                for x in xs:
                    if i not in x[:2]: continue
                    al,h=(x[2],x[4]) if x[0]==i else (x[3],x[5]); q=B[i][5]; c=CLR-grow/2
                    off=[-h,h+B[i][3],HEAD/k+h]+([o/k+z*h for o in (q-c-RAMP,q-c,q+c,q+c+RAMP) for z in (-1,1)] if q else [])
                    ev+=[(al+o)%360 for o in off]
                ev=sorted(set(ev)); ev.append(ev[0]+360)
                for a,b in zip(ev,ev[1:]):
                    if b-a<1e-7: continue
                    t=(a+b)/2; cells.append([tuple(0 if i not in x[:2] else status(B[i],t,*((x[2],x[4]) if x[0]==i else (x[3],x[5])),grow) for x in xs),a,b])
            else:
                top,end=YT-LS/2,-RB-LS/2-4
                ev=sorted({top,end,*[e for x in xs if x[1]==N for e in (x[3]-x[5]-LS/2,x[3]+x[5]+LS/2) if end<e<top]},reverse=True)
                for b,a in zip(ev,ev[1:]):
                    t=(a+b)/2; cells.append([tuple(2 if x[1]==N and abs(t-x[3])<x[5]+LS/2 else 0 for x in xs),a,b])
            out=[]
            for c in cells:
                if out and out[-1][0]==c[0]: out[-1][1:]=[min(out[-1][1],c[1]),max(out[-1][2],c[2])]
                else: out.append(c)
            if i<N and len(out)>1 and out[0][0]==out[-1][0]: out[0][1]=out[-1][1]-360; out.pop()
            n=len(out); cyc=i<N; le=lambda a,b: all(p==q or p==0 or q==2 for p,q in zip(a,b)); keep=[]
            for k in range(n):
                nb=[(k+z)%n for z in (-1,1)] if cyc else [k+z for z in (-1,1) if 0<=k+z<n]
                if not any(q!=k and le(out[q][0],out[k][0]) for q in nb) or (not cyc and k in (0,n-1)): keep.append(k)
            s.stops.append([out[k][0] for k in keep]); s.mid.append([(out[k][1]+out[k][2])/2 for k in keep]); s.span.append([out[k][1:] for k in keep])
            v=[]
            for z,k in enumerate(keep):
                w=[]; q=(k+1)%n
                while (cyc or z+1<len(keep)) and q!=keep[(z+1)%len(keep)]: w.append(out[q][0]); q=(q+1)%n
                v.append(w)
            s.via.append(v)
        s.pair={}
        for i in range(N+1):
            for j in range(N+1):
                sh=[] if i==j or i in skip or j in skip else [m for m,x in enumerate(xs) if {i,j}=={x[0],x[1]}]
                for p,a in enumerate(s.stops[i]):
                    for q,b in enumerate(s.stops[j]):
                        s.pair[i,p,j,q]=(all(fine(a[m],b[m]) for m in sh), all(fine(w[m],b[m]) for w in s.via[i][p] for m in sh))
        s.skip=skip
    def near(s, i, t):
        "the stop whose range is closest to angle (or ship place) t"
        d=lambda k: min(max(s.span[i][k][0]-u, u-s.span[i][k][1], 0) for u in ((t-360,t,t+360) if i<s.N else (t,)))
        return min(range(len(s.stops[i])), key=d)
    def start(s): return tuple(s.near(i,b[4]) for i,b in enumerate(s.B))+(0,)
    def moves(s, st):
        for i in range(s.N+1):
            if i in s.skip: continue
            n=len(s.stops[i])
            for d in (-1,1):
                p=st[i]
                for k in range(1,n):
                    e=p if d>0 else p-1; p+=d
                    if i<s.N: e%=n; p%=n
                    elif not 0<=p<n: break
                    if not all(s.pair[i,p,j,st[j]][0] and s.pair[i,e,j,st[j]][1] for j in range(s.N+1) if j!=i): break
                    yield (i,d,k), st[:i]+(p,)+st[i+1:]
    def won(s, st): return st[-1]==len(s.stops[-1])-1
def name(i,N): return "ship" if i==N else "arm %d"%(i+1)
if __name__=="__main__":
    b=Board(); st=b.start(); r=explore(st,b.moves,b.won)
    print("stops per part",[len(x) for x in b.stops],"crossings",len(b.xs),"of arms",sum(x[1]<b.N for x in b.xs))
    print({k:v for k,v in r.items() if k[0]!="_" and k not in("route","hardest_start")})
    far=r["_far"]; s=st; net=[0]*(b.N+1)
    for (i,d,k) in r["route"]:
        opts=list(b.moves(s)); good=sum(far[n]<far[s] for _,n in opts); z0=b.mid[i][s[i]]
        n=next(n for l,n in opts if l==(i,d,k)); z=b.mid[i][n[i]]; t=abs(z-z0) if i==b.N else (d*(z-z0))%360; net[i]+=d*t
        print("  %-6s %+4.0f %-8s legal slides %2d, of which %d help"%(name(i,b.N),d*t,"mm" if i==b.N else "degrees",len(opts),good)); s=n
    print("net turn of each part over the route",[round(x) for x in net])
    print("careless random play, median moves:",careless(st,b.moves,b.won,tries=60,cap=20000))
    for i in range(b.N):
        q=Board(skip=(i,)); t=explore(q.start(),q.moves,q.won); print("without arm",i+1,"shortest",t["shortest"])
    q=Board(noarch=True); t=q.start(); print("arches filled in: start legal",all(q.pair[i,t[i],j,t[j]][0] for i in range(6) for j in range(6) if i!=j))
    for g in (.4,.8,-.8):
        q=Board(grow=g); t=q.start(); legal=all(q.pair[i,t[i],j,t[j]][0] for i in range(6) for j in range(6) if i!=j)
        print("parts %+.1f mm"%g,"start legal",legal,"shortest",explore(t,q.moves,q.won)["shortest"] if legal else None)
