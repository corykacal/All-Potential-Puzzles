import subprocess,sys
from PIL import Image,ImageDraw
COL=["#3f8f4f","#5db56a","#8fd08f","#4a9fb0","#7fc6d6","#b06ad0","#ee7f2d"]
def view(params,states=(),out="v.png",cols=6,maxn=12,sc=1.5):
    t=subprocess.run(["./s2","dump","0"]+list(map(str,params))+list(map(str,states)),capture_output=True,text=True).stdout.splitlines()
    E=list(map(float,t[0].split()[1:])); fr=[];
    for l in t[1:]:
        k=l.split()
        if k[0]=="S": fr.append(dict(s=k[1:],D=[],J=[]))
        elif k[0]=="N": fr[-1]["n"]=k[1:]
        elif k[0]=="J": fr[-1]["J"].append(list(map(float,k[2:4])))
        else: fr[-1]["D"].append((int(k[1]),*map(float,k[2:])))
    fr=fr[:maxn]; w,h=int(260*sc),int(260*sc); cols=min(cols,len(fr)); rows=-(-len(fr)//cols)
    im=Image.new("RGB",(w*cols,h*rows),"white"); d=ImageDraw.Draw(im)
    import math
    for i,f in enumerate(fr):
        ox,oy=(i%cols)*w+w/2,(i//cols)*h+h*.58
        P=lambda x,y:(ox+x*sc,oy-y*sc)
        pts=[(E[0]*math.cos(a/50*math.pi),(E[1] if a<50 else E[2])*math.sin(a/50*math.pi)) for a in range(100)]
        d.polygon([P(*p) for p in pts],fill="#fbf5e0",outline="black"); d.line([P(-E[0],E[3]),P(E[0],E[3])],fill="#aaa")
        for (k,x,y,r) in f["D"]:
            a,b=P(x,y); d.ellipse([a-r*sc,b-r*sc,a+r*sc,b+r*sc],fill=COL[k])
        for x,y in f["J"]: a,b=P(x,y); d.ellipse([a-4,b-4,a+4,b+4],fill="black")
        d.text((ox-w/2+5,(i//cols)*h+4),f["s"][0]+" "+" ".join(f["s"][1:])+" | "+" ".join(f["n"]),fill="black")
    im.save(out); return fr
if __name__=="__main__": view(sys.argv[1].split(),sys.argv[2:])
