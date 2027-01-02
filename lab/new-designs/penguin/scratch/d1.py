import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
C=19; D=42
def up(s): return s.rotate([90,0,0])
def cells(rows):
    return unary_union([rect2((x-len(r)/2)*C,(len(rows)/2-y-1)*C,(x-len(r)/2+1)*C,(len(rows)/2-y)*C) for y,r in enumerate(rows) for x,ch in enumerate(r) if ch!='.'])
def body(kind,rows,R=66,r=40,HY=66):
    out=unary_union([disc2(R),affinity.translate(disc2(r),0,HY)]).convex_hull if kind!="dar" else unary_union([disc2(R),affinity.translate(disc2(46),0,46)]).convex_hull
    well=cells(rows).buffer(1.2,join_style=1)
    b=solid2(out.buffer(-3),D)+solid2(out,D-3,1.5)
    b=b-solid2(well,D,4)
    parts=[]
    if kind=="pen":
        parts.append((b,"navy"))
        rim=well.buffer(5)-well
        parts.append((solid2(rim,1.6,D-.2),"white"))
        face=unary_union([affinity.translate(disc2(15),-13,HY+2),affinity.translate(disc2(15),13,HY+2)]).buffer(2).buffer(-2)
        face=face.union(affinity.translate(affinity.scale(disc2(20),1,.6),0,HY-9)).intersection(out.buffer(-5))
        parts.append((solid2(face,1.6,D-.2),"white"))
        for s in(-1,1): parts.append((rod(5,2).translate([s*13,HY+5,D+1.2]),"black"))
        bk=solid2(Polygon([(-9,0),(9,0),(0,-13)]).buffer(1.5),9,0,top=.55).translate([0,HY-2,D+1])
        parts.append((bk,"orange"))
        for s in(-1,1):
            ft=unary_union([affinity.translate(affinity.scale(disc2(6),.8,1.5),s*26+k*8,-R+9-abs(k)*-1.5) for k in(-1,0,1)]).buffer(1)
            parts.append((solid2(ft,8,D-1),"orange"))
    else:
        parts.append((b,"red"))
        face=affinity.translate(affinity.scale(disc2(33),1,.78),0,62)
        parts.append((solid2(face,1.6,D-.2),"white"))
        for s in(-1,1):
            parts.append((solid2(affinity.translate(disc2(8.5),s*14,64)-affinity.translate(disc2(7),s*14,64),1.2,D+1.2),"black"))
            parts.append((solid2(affinity.translate(affinity.rotate(rounded(20,5,2.4),s*-18),s*15,78),2.4,D+1),"black"))
        parts.append((rod(4,2).translate([-14,64,D+1]),"black"))
        parts.append((solid2(path2([(-7,46),(0,44),(7,46)],2.4),1.4,D+1.2),"black"))
        parts.append((solid2(well.buffer(3.5)-well,1.6,D-.2),"yellow"))
    return parts,out
def blocks(rows,col):
    ps={}
    for y,r in enumerate(rows):
        for x,ch in enumerate(r):
            if ch not in '._': ps.setdefault(ch,[]).append(((x-len(r)/2+.5)*C,(len(rows)/2-y-.5)*C))
    res=[]
    for k,v in ps.items():
        xs=[a for a,_ in v];ys=[b for _,b in v]; w=max(xs)-min(xs)+C-.8;h=max(ys)-min(ys)+C-.8
        cx,cy=(max(xs)+min(xs))/2,(max(ys)+min(ys))/2
        H=D-4-4+(3 if k=='G' else 0)
        m=solid2(rounded(w,h,3.5),H-1.5,4.2)+solid2(rounded(w-3,h-3,2.5),H,4.2)
        if k=='G': m=m-rod(9,4).translate([0,0,4.2+H-2])
        else: m=m-solid2(rounded(w-9,h-9,2.5),4,4.2+H-2.2)
        res.append((m.translate([cx,cy,0]),"yellow" if k=='G' else col))
        if k=='G': res.append((solid2(heart2(13),1.5,4.2+H-1.8).translate([cx,cy,0]),"red"))
    return res
def put(parts,out,ang):
    """roll by ang degrees and rest on table"""
    h=affinity.rotate(out.convex_hull,ang,origin=(0,0)); lo=h.bounds[1]
    return [(up(s.rotate([0,0,ang])).translate([0,0,-lo]),c) for s,c in parts]
if __name__=="__main__":
    S=[".GGb.","x"] 
    st4=["dGG_","eGG_","faa_","bbcc"]; wn4=["dbb_","eaa_","fGG_","cGG_"]; wn4=["eccb","daab","dGG_","_GG_"]
    st6=[".dGGe.","_dGGef","aa_bbf","._cc_."]; wn6=["._dde.","aabbef","_cGGf_",".cGG_."]
    for kind,st,wn,col in(("pen",st6,wn6,"sky"),("dar",st4,wn4,"navy")):
        P,o=body(kind,st)
        pair(f"d1_{kind}.png",put(P+blocks(st,col),o,112 if kind=="pen" else 118),put(P+blocks(wn,col),o,0),draft=True,tilt=14,yaw=-20)
