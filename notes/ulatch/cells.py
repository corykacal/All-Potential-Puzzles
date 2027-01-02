# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# real cells: universal box with n plates, V docks, and the pocket with pawl and lifter
import itertools, random, sys
def positions(n): return list(itertools.product((0,1), repeat=n))
def pairs(n):
    P = positions(n); L = [(x,x) for x in P]
    for x in P:
        for i in range(n):
            if x[i] == 0: L.append((x, x[:i]+(1,)+x[i+1:]))
    return L
def build(n, docks, R):
    V = len(docks)
    D = lambda v,i,b: b == docks[v][0][i] or b == docks[v][1][i]
    good = lambda v: 0 <= v < V and R(docks[v][0]) and R(docks[v][1])
    def room(x,y,z):
        return ((y%4==0 and 0<=y<4*n and -4<=x and 2*x<=4*V+6+y and 0<=z and 4*z<=4*V+12+4*n-y) or
         (y%4!=0 and -2<=y<4*n and 0<=x<=2*V-2 and -1<=z<=1) or
         (0<=x<=2*V-2 and -4<=y<=4*n+4 and z==-1) or
         (0<=x<=2*V-2 and -1<=z<=V+2 and (y==4*n+4 or (y==4*n+5 and x%2==0))) or
         (y%4!=0 and -1<=y<4*n and -5<=x<=-2 and 3<=z<=V+2) or
         (x==-5 and -1<=y<=4*n+4 and 3<=z<=V+2) or
         (-5<=x<=2*V-1 and 4*n+1<=y<=4*n+4 and 3<=z<=2*V+2 and not (x==-2 and z==V+2 and y<=4*n+2)))
    hole = lambda i,x,z: any(D(v,i,b) and ((x==2*v-b and z==1) or (x==-2-b and z==3+v)) for v in range(V) for b in (0,1))
    def plate(i): return {(x,4*i,z) for x in range(-4,2*V+3+2*i) for z in range(0,V+4+n-i) if not hole(i,x,z)}
    comb = {(0,y,z) for y in range(-5,4*n+6) for z in range(-1,V+4) if (z==-1 and -4<=y<=4*n+4) or (y%4==2 and -2<=y<=4*n-6 and -1<=z<=1) or (y%4==3 and -1<=y<=4*n-5 and z==1) or (y==4*n+4 and -1<=z<=V+2) or (y==4*n+3 and z==V+2)}
    key = {(x,y,z) for x in range(-5,2*V) for y in range(0,4*n+5) for z in range(3,V+4) if (x==-5 and z==3 and 3<=y<=4*n+4) or (z==3 and y%4==3 and 3<=y<=4*n-1 and -5<=x<=-2) or (z==3 and x==-2 and y%4!=0 and 1<=y<=4*n-1) or
           ((3<=z<=V+3 and y in (4*n+3,4*n+4)) and not (x==-2 and z<=V+2 and good(V+2-z)) and not (y==4*n+4 and z<=V+2 and x%2==0 and 0<=x<=2*V-2 and good(x//2)))}
    X, Y, Z = 2*V+2*n-1, 4*n-9, 3
    nook = lambda x,y,z: z==Z and ((X<=x<=X+3 and Y<=y<=Y+1) or (x==X+3 and Y<=y<=Y+6) or (x==X+2 and Y+5<=y<=Y+6))
    pawl = {(X+2,Y+5,Z),(X+3,Y+5,Z)}
    lifter = {(x,Y,Z) for x in range(X,X+4)} | {(X+3,y,Z) for y in range(Y,Y+5)}
    parts = [plate(i) for i in range(n)] + [comb, key, pawl, lifter]
    full = lambda x,y,z: room(x,y,z) or nook(x,y,z)
    return V, room, nook, full, parts, (X,Y,Z)
def port(n, V):  # conditions of the general lemma
    docks = [random.choice(pairs(n)) for _ in range(V)]
    V, room, nook, full, parts, (X,Y,Z) = build(n, docks, lambda x: True)
    la, bu = parts[n-1], parts[n-2]
    for x in range(X-1,X+5):
        for y in range(Y-1,Y+8):
            for z in range(Z-1,Z+2):
                if room(x,y,z) and not ((y==Y+5 and x<=X+2) or (y==Y+1 and x<=X)): return "wall", (x-X,y-Y,z-Z)
    if not ((X,Y+5,Z) in la and (X+1,Y+5,Z) in la and (X+2,Y+5,Z) not in la): return "latch end"
    if not ((X-1,Y+1,Z) in bu and (X,Y+1,Z) not in bu): return "button end"
    if not (room(X+2,Y+5,Z) and room(X,Y+1,Z)): return "slot"
    for k,p in enumerate(parts[:n+2]):   # same: every place that fits the larger room fits the old room
        for dx in range(-4,2*V+2*n+8):
            for dy in range(-4*n-6,4*n+8):
                for dz in range(-V-n-4,V+n+6):
                    if all(full(x+dx,y+dy,z+dz) for x,y,z in p) and not all(room(x+dx,y+dy,z+dz) for x,y,z in p): return "same", k, (dx,dy,dz)
    return "ok"
def bfs(n, docks, R, start):
    V, room, nook, full, parts, O = build(n, docks, R)
    k = len(parts)
    fitc, apc = {}, {}
    def fit(p, a):
        q = (p,a)
        if q not in fitc: fitc[q] = all(full(x+a[0],y+a[1],z+a[2]) for x,y,z in parts[p])
        return fitc[q]
    def apart(p,a,q,b):
        d = (p,q,b[0]-a[0],b[1]-a[1],b[2]-a[2])
        if d not in apc: apc[d] = not any((x-d[2],y-d[3],z-d[4]) in parts[q] for x,y,z in parts[p])
        return apc[d]
    legal = lambda a: all(fit(p,a[p]) for p in range(k)) and all(apart(p,a[p],q,a[q]) for p in range(k) for q in range(p+1,k))
    e = next(v for v,d in enumerate(docks) if d == (start,start))
    s0 = tuple((b,0,0) for b in start) + ((2*e,1,0),(0,-2,e),(0,0,0),(0,0,0))
    if start[n-1] == 0 or True: pass
    assert legal(s0) or legal(s0[:-2]+((0,1,0),(0,0,0))), "start"
    if not legal(s0): s0 = s0[:-2]+((0,1,0),(0,0,0))
    seen = {s0:0}; Q = [s0]; G = {}
    dirs = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    for s in Q:
        G[s] = []
        for d in dirs:
            mv = [(a[0]+d[0],a[1]+d[1],a[2]+d[2]) for a in s]
            can = [fit(p,mv[p]) for p in range(k)]
            # all groups closed under pushing: enumerate all subsets
            for g in range(1,2**k):
                if any((g>>p)&1 and not can[p] for p in range(k)): continue
                t = tuple(mv[p] if (g>>p)&1 else s[p] for p in range(k))
                if t in seen: G[s].append(t); continue
                if legal(t): seen[t] = 1; Q.append(t); G[s].append(t)
    return seen, G, legal, k
if __name__ == "__main__":
    random.seed(1)
    for n in (2,3,4):
        for V in (1,2,3,5,8):
            print("port", n, V, port(n,V)) if V <= 8//n+1 else None
    n = 2; docks = pairs(n)
    for trial in range(5):
        allowed = set(positions(n)) if trial == 0 else set(random.sample(positions(n), random.choice((2,3,4))))
        start = sorted(allowed)[0]
        seen, G, legal, k = bfs(n, docks, lambda x: x in allowed, start)
        pocket = all(s[k-2] in ((0,0,0),(0,1,0)) and s[k-1] in ((0,0,0),(0,1,0)) for s in seen)
        inR = all(tuple(s[i][0] for i in range(n)) in allowed for s in seen)
        # falling pawl
        down = lambda s: s[:k-2] + ((s[k-2][0],s[k-2][1]-1,s[k-2][2]),s[k-1])
        up = lambda s: s[:k-2] + ((s[k-2][0],s[k-2][1]+1,s[k-2][2]),s[k-1])
        res = {}
        for nm, f in (("down",down),("over",up)):
            def settle(s):
                while legal(f(s)): s = f(s)
                return s
            rest = [s for s in seen if not legal(f(s))]
            outs, ins, flips = set(), set(), set()
            for s in rest:
                for t in G[s]:
                    if all(t[p] == s[p] for p in range(k) if p != k-2): continue
                    u = settle(t); a = tuple(s[i][0] for i in range(n)); b = tuple(u[i][0] for i in range(n))
                    if a != b: flips.add((a,b))
            res[nm] = flips
        und = {(a,b) for a in allowed for b in allowed if sum(x!=y for x,y in zip(a,b)) == 1}
        law = {(a,b) for a,b in und if not (a[n-1] == 0 and b[n-1] == 1 and a[n-2] == 1)}
        reach = {tuple(s[i][0] for i in range(n)) for s in seen}
        f = lambda S: {(a,b) for a,b in S if a in reach and b in reach}
        print("R", sorted(allowed), "states", len(seen), "pocket", pocket, "inR", inR, "law exact", res["down"] == f(law), "turned over: no law", res["over"] == f(und))
