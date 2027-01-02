# Q8 at p=7 and Q16 at p=31,23 with smallest max address
from coord import *
from pick2 import cyc
def bestQ(p,k2,T0):
    """binary dihedral of order 2*k2, cyclic part order k2"""
    out=[]
    for x,z,pn,pm,T in coords(p):
        if T!=T0: continue
        d=hits(p,x,z,T); b=None
        tr0=[g for g in d if (g[0]+g[3])%p==0 and neg(g,p) in d]
        gens=[g for g in d if neg(g,p) in d and len(cyc(g,p))==k2]
        for g in gens:
            c=cyc(g,p)
            if not all(e in d for e in c): continue
            gi=c[-1]
            for h in tr0:
                hi=neg(h,p)
                if mulm(mulm(h,g,p),hi,p)!=gi: continue
                els=c+[mulm(e,h,p) for e in c]
                if all(e in d for e in els):
                    m=max(d[e] for e in els)
                    if b is None or m<b[0]: b=(m,g,h,[d[e] for e in els])
        if b: out.append((b[0],p,x,z,pn,pm,T,b[1:]))
    out.sort(); return out[:1]
print('Q8 p=7',bestQ(7,4,84)); print('Q16 p=31',bestQ(31,8,7440)); 
