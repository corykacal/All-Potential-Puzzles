import sys,pickle; from climb3 import *
import climb3 as c3
from PIL import Image, ImageDraw
def outline(arm,th):
    x,y,q=arm; c,s=math.cos(th),math.sin(th); return np.c_[x+c*q[:,0]-s*q[:,1],y+s*q[:,0]+c*q[:,1],q[:,2]]
def draw2(g,states,ds,out,cols=3,z=3):
    W_,H_=230*z//1,170*z; n=len(states); im=Image.new("RGB",(W_*cols,H_*(-(-n//cols))),"white"); dr=ImageDraw.Draw(im); arms=[c3.geo(a,1.5) for a in g["arms"]]
    for k,(d,*ths) in enumerate(states):
        ox,oy=(k%cols)*W_,(k//cols)*H_; f=lambda x,y,r:dr.ellipse if 0 else None
        def disc(x,y,r,c): X,Y=ox+(x+110)*z,oy+(85-y)*z; dr.ellipse([X-r*z,Y-r*z,X+r*z,Y+r*z],fill=c)
        dr.rectangle([ox,oy,ox+W_-3,oy+H_-3],outline="black"); disc(*c2.HEAD,"#ddd"); sh=d0+d*ds
        dr.rectangle([ox+(sh+g["masts"][0]-8+110)*z,oy+74*z,ox+(sh+g["masts"][-1]+10+110)*z,oy+96*z],fill="#eee")
        for r in g["rocks"]: disc(*r,"#999")
        for a,t,c in zip(arms,ths,("#d8432f","#7a5fb5","#2f78c4")):
            for p in outline(a,2*math.pi*t/T): disc(*p,c)
            disc(a[0],a[1],5.5,"#223")
        for m in g["masts"]: disc(m+sh,0,3,"#e0a000")
        dr.text((ox+5,oy+5),f"{k} d={sh:.0f}",fill="black")
    im.save(out)
