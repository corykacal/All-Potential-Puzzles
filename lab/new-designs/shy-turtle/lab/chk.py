import sys; sys.path.insert(0,".")
from sketch_it import *
B=BOARDS["A"]; S=shell(B); b,t=belly()
fl=lambda i,c,h: join(flipper(i,c,h))
bad=[]
# machine: head plate, bars, belly, shell over the whole stroke
for h in range(0,41,2):
    hd,ey=head(h); mc=cam(h)+hd; L,R=bar(0,h),bar(1,h)
    for n,x,y in [("head-belly",mc,b),("head-shell",mc,S),("barL-head",L,mc),("barR-head",R,mc),("barL-belly",L,b),("barR-belly",R,b),("bars",L,R),("barL-shell",L,S),("barR-shell",R,S),("eyes-shell",ey,S)]:
        v=clash(x,y)
        if v>.5: bad.append((n,h,round(v,1)))
# legs against belly, bars, head and each other in every place the shell allows
up=lambda i:{(c,l) for c,l in B[i]["v"]}
for h in range(0,41,4):
    hd,ey=head(h); mc=cam(h)+hd+ey; F={}
    for i in range(4):
        l=h/P
        for c in range(5):
            ok=c==4 or any(k<=l<=k+1 for cc,k in B[i]["v"] if cc==c) or (h%8==0 and any(k==l and c in(cc,cc+1) for cc,k in B[i]["s"]))
            if not ok: continue
            f=F[i,c]=fl(i,c,h)
            for n,y in [("belly",b),("shell",S),("machine",mc),("bar",bar(SY[i]<0,h))]:
                v=clash(f,y)
                if v>.5: bad.append(("leg%d-%s"%(i,n),c,h,round(v,1)))
    for (i,c),f in F.items():
        for (j,d),g in F.items():
            if i<j and clash(f,g)>.5: bad.append(("legs",i,c,j,d,h,round(clash(f,g),1)))
x=(cam(20)+head(20)[0])^b; print("head/belly at",x.bounding_box(),x.volume())
print("unwanted overlaps:",bad)
