import sys,json,time; sys.path.insert(0,"/home/user/work/lantern/final/attack/motion")
from slop import *
L=json.load(open("/home/user/work/lantern/final/logic/layouts/seed9_medium.json"))
def obj(v,p,d):
    r=np.zeros(NV);k=6*BODY[v];r[k:k+3]=d;r[k+3:k+6]=np.cross(p,d);return r
t=time.time(); lp=LP(L,[0]*4,[0]*3); x=lp.solve(obj("w0",(0,0,80),(0,0,1))); print("rows",len(lp.A),time.time()-t)
for e in (0,.4,.5,.8):
    lp=LP(L,[0]*4,[0]*3,end=e); 
    for w in "w0 w3".split():
        z={"w0":93,"w3":21}[w]
        up=max(obj(w,p,(0,0,1))@lp.solve(obj(w,p,(0,0,1))) for p in [(29*math.cos(a),29*math.sin(a),z) for a in np.arange(0,6.28,.5)])
        dn=max(-obj(w,p,(0,0,1))@lp.solve(-obj(w,p,(0,0,1))) for p in [(29*math.cos(a),29*math.sin(a),z) for a in np.arange(0,6.28,.5)])
        side=max(obj(w,(0,0,z),(math.cos(a),math.sin(a),0))@lp.solve(obj(w,(0,0,z),(math.cos(a),math.sin(a),0))) for a in np.arange(0,6.28,.5))
        print("end",e,w,"lift",round(obj(w,(0,0,z),(0,0,1))@lp.solve(obj(w,(0,0,z),(0,0,1))),2),"rim up",round(up,2),"rim down",round(dn,2),"side",round(side,2))
