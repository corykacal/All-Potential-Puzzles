from s1 import *
import json
def cap(r0,r1,a,w): 
    t=math.radians(a); c,s=math.cos(t),math.sin(t); return LineString([(r0*c,r0*s),(r1*c,r1*s)]).buffer(w,12)
def parts(g):
    def cres(R,o): return disc2(R)-at(disc2(R),0,-o)
    def eye(ls):
        e=cres(g["re"],g["oe"])
        for a,L in ls: e=e.union(cap(g["re"]-3,g["re"]+L-g["w"]/2,a,g["w"]/2))
        return e
    l=eye(g["L"]); r=affinity.scale(l,-1,1,origin=(0,0)) if g["sym"] else eye(g["R"])
    m=cres(g["rm"],g["om"])
    for a,d,w in g["bite"]:
        t=math.radians(a); q=g["rm"]-d+w; m=m.difference(at(disc2(w),q*math.cos(t),q*math.sin(t)))
    for a,L in g["bump"]: m=m.union(cap(g["rm"]-3,g["rm"]+L-2.5,a,2.5))
    for a,L in g["tooth"]:
        s=math.sin(math.radians(a)); b=g["om"]*s; r0=-b+math.sqrt(max(0,b*b-g["om"]**2+g["rm"]**2)); m=m.union(cap(r0+1,r0-L+2,a,2))
    n=None
    if g["nr"]>0:
        n=at(disc2(g["nr"]),0,g["ny"])
        for a,L in g["nose"]: n=n.union(at(cap(0,L-2.2,a,2.2),0,g["ny"]))
    return [l,r,m],[(-g["x"],g["y"]),(g["x"],g["y"]),(0,g["my"])],n
MD={"sad":(7,65,0),"happy":(0,0,36),"asleep":(36,36,36),"angry":(65,7,0)}
def reg(m,tol=2):
    o=[]
    for c in MD[m]: d=(np.arange(N)-c+36)%72-36; o.append(abs(d)<=tol)
    return o[0][:,None,None]&o[1][None,:,None]&o[2][None,None,:]
def route(f,src,dst):
    """one shortest route in turns: list of states where turns end"""
    R=[runs(f,a) for a in range(3)]; d=bfs(f,src,R); R=[np.moveaxis(R[a],-1,a) for a in range(3)]; v=np.where(dst&f&(d>=0),d,9999)
    if v.min()==9999: return None
    s=np.unravel_index(v.argmin(),v.shape); out=[s]
    while d[s]>0:
        k=d[s]; best=None
        for a in range(3):
            ix=list(s); ix[a]=slice(None); line=d[tuple(ix)]; same=R[a][tuple(ix)]==R[a][s]
            c=[i for i in range(N) if same[i] and line[i]==k-1]
            if c:
                i=min(c,key=lambda i:min((i-s[a])%N,(s[a]-i)%N)); t=list(s); t[a]=i; best=tuple(t); break
        s=best; out.append(s)
    return out[::-1]
def show(out,g,states,cols=6,S=3,colors=("yellow","yellow","yellow")):
    sh,ce,no=parts(g); head=unary_union([at(disc2(46),0,10),at(disc2(38),0,-16)]); W=300; rows=-(-len(states)//cols)
    im=Image.new("RGB",(W*cols,W*rows),"white"); d=ImageDraw.Draw(im)
    def poly(s,c,ox,oy):
        for q in ([s] if s.geom_type=="Polygon" else s.geoms): d.polygon([(ox+x*S,oy-y*S) for x,y in q.exterior.coords],fill=COLORS.get(c,c))
    for i,st in enumerate(states):
        ox,oy=(i%cols)*W+W/2,(i//cols)*W+W/2
        poly(head,"navy",ox,oy)
        if no: poly(no,"grey",ox,oy)
        prev=states[i-1] if i else st
        for k in range(3): poly(at(rot(sh[k],float(st[k])*ST),*ce[k]),"orange" if i and prev[k]!=st[k] else colors[k],ox,oy)
        d.text((ox-W/2+5,oy-W/2+5),str(i)+" "+str(tuple(int(x)*5 for x in st)),fill="black")
    im.save(out)
from PIL import Image, ImageDraw
