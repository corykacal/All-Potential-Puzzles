from coord import *
def cyc(g,p):
    r=[(1,0,0,1)];h=g
    while h!=(1,0,0,1): r.append(h);h=mulm(h,g,p)
    return r
def best_cyc(p,k,T0=None,avoid=()):
    out=[]
    for x,z,pn,pm,T in coords(p):
        if T0 and T!=T0: continue
        if any(T%q==0 for q in avoid): continue
        d=hits(p,x,z,T)
        b=None
        for g in d:
            if neg(g,p) not in d: continue
            c=cyc(g,p)
            if len(c)==k and all(e in d for e in c):
                m=max(d[e] for e in c)
                if b is None or m<b[0]: b=(m,g,[d[e] for e in c])
        if b: out.append((b[0],p,x,z,pn,pm,T,b[1:]))
    out.sort(); return out[:2]
print('C8 p=23 T=1012',best_cyc(23,8,1012))
print('C8 p=7',best_cyc(7,8))
print('C8 p=17',best_cyc(17,8,136))
print('C4 p=23 T=253',best_cyc(23,4,253))
