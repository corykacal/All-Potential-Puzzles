from geo2 import *
M=(0x179,0x18d,0x345,0x13b)
U,D=inner(1),inner(-1); L,R=outer(M[0],M[1],-1),outer(M[2],M[3],1)
for n,m in (("U",U),("L",L),("R",R)): print(n,[round(x.volume()) for x in m.decompose()])
E0=eyeball()
def frame():
    f,lip=bezel(); S=[]
    for th,n,w,l,t,off in ((58,18,15,17,4.2,0),(74,20,18,20,5,.5),(92,20,20,22,5,0)):
        for k in range(n): S.append(put(leaf(w,l,t),th,360*(k+off)/n,RF-1.2))
    S=join(S)-sph(RC)-rod(RC*s_(APER)+5,90)
    bowl=(sph(RF)-sph(RC)).trim_by_plane((0,0,-1),0)
    horns=[]
    for a,len_ in ((-46,26),(-24,38),(0,46),(24,38),(46,26)):
        p=[(0,RF*.8,16),(0,RF+6,10),(0,RF+len_*.55,-4),(0,RF+len_*.9,-24),(0,RF+len_,-40)]; h=horn(p,[9,8,6,3.4,.8]); horns.append(h.rotate((0,0,-a)))
    horns=join(horns)-sph(RC)
    return [(notch(f+S+bowl),"navy"),(notch(lip),"#55697e"),(horns,"grey")]
F=frame()
TILT=66
def foot():
    w=[]
    b=Manifold.batch_hull([rod(44,6,64).scale((1.25,1,1)).translate([0,18,-66]),sph(38,48).translate([0,10,-6])])
    return b
FT=foot()
def scene(u,d,l,r,cov=True):
    P=E0+[(rx(U,u),"teal"),(rx(D,-d),"teal"),(ry(L,-l),"red"),(ry(R,r),"red")]+(F if cov else [])
    W=[(m.rotate((TILT,0,0)),c) for m,c in P]
    if cov: W.append((FT-sph(RC+2),"navy"))
    return W
if __name__=="__main__":
    film("p2.png",[scene(0,0,0,0),scene(46,46,50,50)],draft=True,tilt=20,yaw=-14,zoom=1.1)
