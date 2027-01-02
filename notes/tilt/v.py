# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys; sys.path.insert(0,"lab")
from tilt_rods import *
# solids against the table
for n,pats in ((1,[(True,)]),(2,[(True,False),(None,True)]),(3,[(True,False,True)]),(2,[(False,False),(True,True)])):
    g=Hourglass(n,pats); s=Solids(g); ok=bad=0
    places=[(p,q) for p in range(-1,n+1) for q in range(-1,3)]
    for t in product(range(-1,6),repeat=n):
        for rods in product(places,repeat=len(pats)):
            table=all(0<=a<=4 for a in t) and all(w in g.free(z,t) for z,w in zip(pats,rods))
            real=s.fits([(0,a,0) for a in t],[(p,0,q) for p,q in rods])
            assert table==real,(t,rods,table,real); ok+=1
    # single side steps of every part from every fitting arrangement leave the box or hit
    for t in product(range(5),repeat=n):
        for rods in product([(p,q) for p in range(n) for q in (0,1)],repeat=len(pats)):
            if not s.fits([(0,a,0) for a in t],[(p,0,q) for p,q in rods]): continue
            for i in range(n):
                for d in ((1,0),(-1,0),(0,1),(0,-1)):
                    pl=[(0,a,0) for a in t]; pl[i]=(d[0],t[i],d[1])
                    assert not s.fits(pl,[(p,0,q) for p,q in rods]); bad+=1
            for r in range(len(pats)):
                for e in (1,-1):
                    ro=[(p,0,q) for p,q in rods]; ro[r]=(rods[r][0],e,rods[r][1])
                    assert not s.fits([(0,a,0) for a in t],ro); bad+=1
    print(n,pats,"arrangements",ok,"side steps refused",bad)
