import math
from bitten_discs import *
for f,d in ((44,90),(42,90),(35,72),(35,90),(40,82),(29.9,60)):
    for e in (0,.01):
        D=2*math.cos(f*DEG)
        disc=Disc(1,D,e); dd=d*DEG
        if disc.m>=dd/2: continue
        pts=lens_points(disc,80)+[(D/2+ (u/40-.5)*(2-D), v/40*math.sin(disc.f)) for u in range(41) for v in range(-40,41) if math.hypot(D/2+(u/40-.5)*(2-D),v/40*math.sin(disc.f))<1 and math.hypot(D/2-(u/40-.5)*(2-D),v/40*math.sin(disc.f))<1]
        bad=[];gg=0
        N=30
        for i in range(-N,N+1):
            for j in range(-N,N+1):
                a=dd/2*i/N;b=dd/2*j/N
                A=[a,a-math.copysign(dd,a)];B=[b,b-math.copysign(dd,b)]
                fr=disc.free_bites(A,B)
                unc=any(not covered(disc,A,B,x,y) for x,y in pts)
                bdy=any(not covered(disc,A,B,x,y) for x,y in pts[:81*12])
                if not fr and not bdy: gg+=1
                if not fr and not unc: bad.append((round(a/DEG,1),round(b/DEG,1)))
        print(f,d,e,round(disc.m/DEG,2),"boundary covered but not single:",gg,"really free:",len(bad),bad[:6])
