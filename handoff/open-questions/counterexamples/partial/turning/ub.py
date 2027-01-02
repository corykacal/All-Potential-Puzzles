from geo import *
def pairs(n):
    P=[()]
    for _ in range(n): P=[(b,)+p for p in P for b in (0,1)]
    out=[]
    for x in P:
        out.append((x,x))
        for i in range(n): out.append((x,tuple(b^(j==i) for j,b in enumerate(x))))
    return out
class UB:
    def __init__(s,n,R):
        s.n=n; s.p=pairs(n); s.V=len(s.p); s.R=set(R); s.goodset={v for v,(x,y) in enumerate(s.p) if x in s.R and y in s.R}
    def good(s,v): return v in s.goodset
    def D(s,v,i,b): return 0<=v<s.V and b in (s.p[v][0][i],s.p[v][1][i])
    def hollow(s,x,y,z):
        n,V=s.n,s.V
        return ((y%4==0 and 0<=y<4*n and -4<=x and 2*x<=4*V+6+y and 0<=z and 4*z<=4*V+12+4*n-y) or
         (y%4!=0 and -2<=y<4*n and 0<=x<=2*V-2 and -1<=z<=1) or
         (0<=x<=2*V-2 and -4<=y<=4*n+4 and z==-1) or
         (0<=x<=2*V-2 and -1<=z<=V+2 and (y==4*n+4 or (y==4*n+5 and x%2==0))) or
         (y%4!=0 and -1<=y<4*n and -5<=x<=-2 and 3<=z<=V+2) or
         (x==-5 and -1<=y<=4*n+4 and 3<=z<=V+2) or
         (-5<=x<=2*V-1 and 4*n+1<=y<=4*n+4 and 3<=z<=2*V+2 and not (x==-2 and z==V+2 and y<=4*n+2)))
    def hole(s,i,x,z): return any(s.D(v,i,b) and ((x==2*v-b and z==1) or (x==-2-b and z==3+v)) for v in range(s.V) for b in (0,1))
    def plate(s,i): return {(x,4*i,z) for x in range(-4,2*s.V+3+2*i) for z in range(0,s.V+4+s.n-i) if not s.hole(i,x,z)}
    def comb(s):
        n,V=s.n,s.V; C={(0,y,-1) for y in range(-4,4*n+5)}
        for y in range(-2,4*n-5):
            if y%4==2: C|={(0,y,z) for z in (-1,0,1)}
        for y in range(-1,4*n-4):
            if y%4==3: C.add((0,y,1))
        C|={(0,4*n+4,z) for z in range(-1,V+3)}; C.add((0,4*n+3,V+2)); return C
    def key(s):
        n,V=s.n,s.V; C={(-5,y,3) for y in range(3,4*n+5)}
        C|={(x,y,3) for y in range(3,4*n) if y%4==3 for x in range(-5,-1)}
        C|={(-2,y,3) for y in range(1,4*n) if y%4}
        for x in range(-5,2*V):
            for z in range(3,V+4):
                for y in (4*n+3,4*n+4):
                    if x==-2 and z<=V+2 and s.good(V+2-z): continue
                    if y==4*n+4 and z<=V+2 and x%2==0 and 0<=x<=2*V-2 and s.good(x//2): continue
                    C.add((x,y,z))
        return C
    def parts(s): return [s.plate(i) for i in range(s.n)]+[s.comb(),s.key()]
    def outside(s):
        n,V=s.n,s.V
        # walls two cells thick around the hollow are enough, parts never leave it
        H={(x,y,z) for x in range(-5,2*V+4+2*n) for y in range(-4,4*n+6) for z in range(-1,2*V+4+n) if s.hollow(x,y,z)}
        return {(x,y,z) for x in range(-7,2*V+6+2*n) for y in range(-6,4*n+8) for z in range(-3,2*V+6+n)}-H
