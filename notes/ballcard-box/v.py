# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys
sys.path.insert(0,'lab')
import ball_card as bc
from PIL import Image, ImageDraw
b=bc.Box(8,8); S=6
W=int((b.W)/100*S); H=int((b.D+2*b.lug)/100*S)
def rect(D,x0,x1,y0,y1,fill,outline=None):
    D.rectangle([x0/100*S, H-(y1+b.lug)/100*S, x1/100*S, H-(y0+b.lug)/100*S],fill=fill,outline=outline)
im=Image.new('RGB',(2*W+20,H),'white'); D=ImageDraw.Draw(im)
def col(h):
    h=h-b.floor
    t={-200:(255,255,255),0:(190,220,255),b.sill:(255,220,150),b.h1:(200,200,200),b.top:(150,150,150),b.over:(170,230,170),b.ceil:(60,60,60),b.sep:(100,100,100)}
    return t.get(h,(255,0,255))
for x0,x1,y0,y1,z in bc.tray(b):
    if isinstance(z,tuple):
        n=24
        for k in range(n):
            f=(k+.5)/n; h=(z[0]*(1-f)+z[1]*f-b.floor)/b.over
            rect(D,x0,x1,y0+(y1-y0)*k//n,y0+(y1-y0)*(k+1)//n,(int(190-20*h),int(220+10*h),int(255-85*h)))
    else: rect(D,x0,x1,y0,y1,col(z))
D2=ImageDraw.Draw(im)
mv={(0,3),(0,5),(1,2),(2,7),(3,1),(4,0),(5,6),(6,2),(4,2)}
off=W+20
for x0,x1,y0,y1,z in bc.lid(b):
    c={0:(255,255,255),b.roof:(220,235,255)}.get(z,(110,110,110))
    rect(D2,x0+off*100//S,x1+off*100//S,y0,y1,c)
for m in mv:
    x,y=b.centre(*m)
    for o in (0,off):
        r=b.hole/200*S; cx=x/100*S+o; cy=H-(y+b.lug)/100*S
        D.ellipse([cx-r,cy-r,cx+r,cy+r],outline=(220,0,0),width=2)
im.save(sys.argv[1])
