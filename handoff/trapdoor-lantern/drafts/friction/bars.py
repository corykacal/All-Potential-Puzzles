import sys,json,subprocess,time; from lp import *
D=json.loads(subprocess.check_output(["node","-e","console.log(JSON.stringify(require('/home/user/work/lantern/final/cad/dims.js')))"]))
BACK=.3; FRONT=.35
def contacts(b,g=0.0):
    zb=D["step"]*b; e=D["endFit"]-2*g; bk=BACK-2*g; fr=FRONT-2*g; C=[]
    fw,tw=D["footW"]/2,D["toothW"]/2; x0,x1=D["barIn"],D["barOut"]; z0=D["footLow"]+zb; z1=min(z0+D["footH"],-.3); T=D["roofTop"]; R0=D["roofZ"]
    for s in (1,-1):
        for x in (x0,x1-1):
            for z in (z0,z1): C.append(((x,s*fw,z),(0,-s,0),e,"foot side"))
            C.append(((x,s*tw,R0+.5),(0,-s,0),e,"roof side low")); C.append(((x,s*tw,min(T,T-(x-D["roofFlat"]))),(0,-s,0),e,"roof side high"))
        C.append(((x0,s*(fw-.5),z0),(1,0,0),bk,"niche back low")); C.append(((x0,s*(fw-.5 if b==2 else D["spineW"]/2),0),(1,0,0),bk,"niche back top"))
        for z in (112.3,T): C.append(((x0,s*tw,z),(1,0,0),bk,"roof back"))
        C.append(((x1,s*4.7,R0),(-1,0,0),fr,"roof front low")); C.append(((x1,s*4.7,R0+5.05+4.7),(-1,0,0),fr,"roof front high"))
        C.append(((x1,s*2.5,-4.5),(-1,0,0),.6,"ring"))
    return C
def pushes(place,b,sgn,errs):
    zb=D["step"]*b; out=[]; r=np.radians
    if place=="pad": pts=[(D["barOut"],y,z) for y in (-D["padW"]/2,0,D["padW"]/2) for z in (D["padTop"]-D["padH"]+zb,D["padTop"]+zb)]
    if place=="top": pts=[(x,y,D["headTop"]+zb) for x in (D["barIn"],D["barOut"]) for y in (-D["toothW"]/2,0,D["toothW"]/2)]
    if place=="tooth": pts=[(x,y,z+zb) for x in (D["toothTip"],) for y in (-D["toothW"]/2,D["toothW"]/2) for z in (21.4-2.6,93.4+2.6)]
    for p in pts:
        for th in errs:
            for az in (range(0,360,45) if th else (0,)):
                out.append((f"{place} {p} tilt {th} az {az}",p,(np.sin(r(th))*np.cos(r(az)),np.sin(r(th))*np.sin(r(az)),sgn*np.cos(r(th)))))
    return out
if __name__=="__main__":
    t=time.time()
    for b in (0,1,2):
        C=contacts(b); P,N,S=vertices(C,[0,1,3,4,5]); print("height",b,"contact sets",len(S),round(time.time()-t,1),"s",flush=True)
        for place,sg in (("pad",(1,-1)),("top",(-1,)),("tooth",(1,-1))):
            for th in (0,15,30,45):
                m,a,n=worst(P,N,S,[q for s in sg for q in pushes(place,b,s,(th,))],hi=12.0); print("  ",place,"error",th,"locks at",round(m,2),a and a[0],a and sorted({C[i][3] for i in a[1]}),round(time.time()-t,1),flush=True)
