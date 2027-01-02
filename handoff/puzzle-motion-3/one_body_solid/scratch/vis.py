import itertools,sys
def cubes(poly):
    n=len(poly); out=set()
    for i in range(n):
        a=poly[i]; b=poly[(i+1)%n]
        assert sum(abs(x-y) for x,y in zip(a,b))==1,(a,b)
        out.add(tuple(2*x for x in a)); out.add(tuple(x+y for x,y in zip(a,b)))
    return out
def closure(cs):
    # doubled coordinates: cube [c,c+1] -> centre 2c+1 ; cells = triples, odd = open unit interval, even = lattice point
    out=set()
    for c in cs:
        out.update(itertools.product(*[(2*x,2*x+1,2*x+2) for x in c]))
    return out
def invisible(cs,lo,hi):
    F=closure(cs)
    rng=[range(2*lo[i],2*hi[i]+1) for i in range(3)]
    free=[]
    for ax in range(3):
        o=[i for i in range(3) if i!=ax]
        sh={(f[o[0]],f[o[1]]) for f in F}
        free.append(sh)
    bad=[]
    for c in itertools.product(*rng):
        if c in F: continue
        if all((c[[i for i in range(3) if i!=ax][0]],c[[i for i in range(3) if i!=ax][1]]) in free[ax] for ax in range(3)): bad.append(c)
    return bad
def wind(poly):
    import math
    t=0
    for i in range(len(poly)):
        a=poly[i];b=poly[(i+1)%len(poly)]
        u=math.atan2(a[1]-.5,a[0]-.5);v=math.atan2(b[1]-.5,b[0]-.5)
        d=(v-u+math.pi)%(2*math.pi)-math.pi
        t+=d
    return round(t/(2*math.pi),3)
if __name__=="__main__":
    P=[(0,0,0),(1,0,0),(1,1,0),(0,1,0),(0,1,1),(0,0,1),(1,0,1),(1,1,1),(1,2,1),(0,2,1),(-1,2,1),(-1,1,1),(-1,0,1),(-1,0,0)]
    cs=cubes(P)
    lo=[min(c[i] for c in cs) for i in range(3)];hi=[max(c[i] for c in cs)+1 for i in range(3)]
    print(len(P),len(set(P)),wind(P),len(cs),lo,hi)
    b=invisible(cs,lo,hi); print(len(b),b[:40])
