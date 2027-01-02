import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../../kit")))
from sketch import *
p=46; h=p*math.sqrt(3)/2
R={'eL':(-p,2*h),'br':(0,2*h),'eR':(p,2*h),'wL':(-p,0),'bk':(0,0),'wR':(p,0),'fL':(-p/2,-h),'fR':(p/2,-h)}
E=[(-p/2,h),(p/2,h)]
pat={'eL':[2],'eR':[1],'br':[2,1],'wL':[3,4],'wR':[0,5],'bk':[5,4][:1],'fL':[4,5],'fR':[4,5]}
def feather(L,w=10):
    t=np.linspace(0,1,24); xs=t*L; ys=w*np.sin(np.pi*np.clip(t*.86+.14,0,1))**.7
    return Polygon(np.r_[np.c_[xs,ys],np.c_[xs[::-1],-ys[::-1]]]).buffer(.5)
def rotor(dirs,a,L=31):
    s=[disc2(12.5)]+[affinity.rotate(feather(L),60*d,origin=(0,0)) for d in dirs]
    return affinity.rotate(unary_union(s),60*a,origin=(0,0))
def scene(turn,cols):
    plate=unary_union([Point(x,y).buffer(20) for x,y in list(R.values())+E]).buffer(8).buffer(-8)
    P=[(solid2(plate,5),"navy")]
    for x,y in E: P+=[(solid2(Point(x,y).buffer(18.5),1.2,5),"yellow"),(solid2(Point(x*.8,y-1).buffer(8),1.2,6.2),"black")]
    for k,(x,y) in R.items():
        P.append((solid2(affinity.translate(rotor(pat[k],turn.get(k,0)),x,y),7,8),cols[k])); P.append((rod(5,2.5).translate([x,y,15]),"white"))
    return [(m.rotate([90,0,0]),c) for m,c in P]
cols=dict(eL='brown',eR='brown',br='tan',wL='brown',wR='brown',bk='orange',fL='tan',fR='tan')
pair("owl1.png",scene(dict(eL=3,eR=3,br=3,wL=4,wR=2,bk=2,fL=1,fR=0),cols),scene({},cols),draft=True,tilt=8,yaw=-14)
