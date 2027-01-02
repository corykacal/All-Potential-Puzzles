# Piecewise linear programs with winding points in triangles, cost in any set of directions. Exploratory, floating point.
# P1 finite elements for circle valued sections; basis of visible lattice: e=(2,1) [w], g=(1,0)
# coordinates (X,Y): visible = X*w + Y*g , triangles of N x M grid, vortex triangles carry a cone.
import numpy as np
from scipy.optimize import minimize
D=29; RD=np.sqrt(29.)
V=np.array([2.,3,4]); W=np.array([1.,1,2]); G=np.array([0.,0,1])   # lifts of w, g
cw=W@V/D; cg=G@V/D
Wp=W-cw*V; Gp=G-cg*V
def unit(u):  # u=(a,b) visible a w + b g -> normalised
    l=np.linalg.norm(u[0]*Wp+u[1]*Gp); return (u[0]/l,u[1]/l)
class Mesh:
    def __init__(s,N,M):
        s.N,s.M=N,M; s.hx,s.hy=1/N,1/M
        s.cx,s.cy=cw/N,cg/M
    def edges(s,phi):
        rx=np.roll(phi,-1,0)-phi; ry=np.roll(phi,-1,1)-phi
        # diagonal (i+1,j)->(i,j+1)
        rd=np.roll(phi,-1,1)-np.roll(phi,-1,0)
        return rx,ry,rd
    def lifts(s,phi):
        rx,ry,rd=s.edges(phi)
        return np.round(rx+s.cx),np.round(ry+s.cy),np.round(rd+s.cy-s.cx)
    def energy(s,phi,nl,dirs,mu,grad=True):
        rx,ry,rd=s.edges(phi); nx,ny,nd=nl
        dx=rx-nx+s.cx; dy=ry-ny+s.cy; dd=rd-nd+s.cy-s.cx   # true omega increments
        # lower tri (i,j),(i+1,j),(i,j+1): circulation dx + dd - dy ; upper (i+1,j+1),(i,j+1),(i+1,j)
        dx2=np.roll(dx,-1,1); dy2=np.roll(dy,-1,0)
        c1=np.rint(dx+dd-dy); c2=np.rint(-dx2-dd+dy2)
        v1=c1!=0; v2=c2!=0
        E=np.zeros(len(dirs)); n=s.N*s.M
        gx=np.zeros_like(phi);gy=gx.copy();gd=gx.copy();gx2=gx.copy();gy2=gx.copy()
        hx,hy=s.hx,s.hy
        for k,((a,b),m) in enumerate(zip(dirs,mu)):
            for (px,py,vv,tag) in ((dx,dy,v1,1),(dx2,dy2,v2,2)):
                w=px/hx*a+py/hy*b; f=np.sqrt(1+D*w*w); f0=np.where(vv,0,f)
                E[k]+=f0.sum()/2/n
                g=np.where(vv,0,D*w/f)*m/2/n
                if tag==1: gx+=g*a/hx; gy+=g*b/hy
                else: gx2+=g*a/hx; gy2+=g*b/hy
            # cones: contribution 1*area + sqrt D * sum |d| * (|p x u|+|q x u|)/2, centroid apex, normalised area (unit cell =1)
            P=np.array([[-1/3,-1/3],[2/3,-1/3],[-1/3,2/3]])*[hx,hy]; cr=abs(P[:,0]*b-P[:,1]*a)
            for (vv,ex,ey,tag) in ((v1,dx,dy,1),(v2,dx2,dy2,2)):
                if vv.any():
                    E[k]+=vv.sum()/2/n
                    for (e,q,nm) in ((ex,(cr[0]+cr[1])/2,'x'),(ey,(cr[0]+cr[2])/2,'y'),(dd,(cr[1]+cr[2])/2,'d')):
                        # increments relative to section phi need not be the omega increments; difference is O(h) exact affine part: use omega (gauge affine) bound
                        E[k]+=RD*q*np.abs(np.where(vv,e,0)).sum()
                        t=m*RD*q*np.where(vv,np.sign(e),0)
                        if nm=='d': gd+=t
                        elif nm=='x': 
                            if tag==1: gx+=t
                            else: gx2+=t
                        else:
                            if tag==1: gy+=t
                            else: gy2+=t
        gx+=np.roll(gx2,1,1); gy+=np.roll(gy2,1,0)
        Gr=np.roll(gx,1,0)-gx+np.roll(gy,1,1)-gy+np.roll(gd,1,1)-np.roll(gd,1,0)
        return E,Gr,(int(v1.sum()),int(v2.sum()))
    def opt(s,phi,dirs,mu,rounds=30,it=400):
        best=np.inf
        for r in range(rounds):
            nl=s.lifts(phi)
            f=lambda x:(lambda o:(float(mu@o[0]),o[1].ravel()))(s.energy(x.reshape(s.N,s.M),nl,dirs,mu))
            res=minimize(f,phi.ravel(),jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxfun=2*it))
            phi=res.x.reshape(s.N,s.M)
            if res.fun>best-1e-6: break
            best=res.fun
        nl=s.lifts(phi);E,_,nv=s.energy(phi,nl,dirs,mu)
        return phi,E,nv
