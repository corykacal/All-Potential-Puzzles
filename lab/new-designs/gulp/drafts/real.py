import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
from sketch_it import *
b=solve.Box(); w=join(solids(chest())); wn=dict(zip("body teeth bands hinge".split(),solids(chest())))
T=tongue(1)[0][0]
for n,m in wn.items():
    print(n,"tongue out",round(clash(T,m),1),"in",round(clash(tongue(0)[0][0],m),1),[ (nn,round(clash(x,m),1)) for nn,x in zip("lid bands pal white eyes slit".split(),solids(jaw(FANGS,0)))])
for f in ("L00",):
    fs=fang_solid(f); _,_,arc=solve.fang(f); cl=[turned(fs,a) for a in range(0,90,1)]; sw=join(cl)
    e,c,_=solve.fang(f); bad=0
    for n in solve.PIECES:
        for k,(m,h,M,t) in enumerate(b.P[n]):
            if m&arc and not m&(e|c):
                v=max(clash(sw,s) for s,_ in seated(n,M,t))
                if v<8: print(n,k,[(x,y,z) for x in range(5) for y in range(3) for z in range(2) if m&solve.bit(x,y,z)],round(v,1)); bad+=1
    print(f,"weak",bad)
