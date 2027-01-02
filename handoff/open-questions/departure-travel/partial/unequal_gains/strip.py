# Cost of a torn program with several strips, each with two slopes. Needs torn.py. Exploratory, floating point.
from torn import *
def Gz(t):
    n=np.floor(t);f=t-n
    return n/4+np.where(f<=.5,f*f/2,.25-(1-f)**2/2)
def mz(t0,t1): # mean of dist to Z on linear segment
    d=t1-t0
    with np.errstate(divide='ignore',invalid='ignore'): r=(Gz(t1)-Gz(t0))/d
    return np.where(np.abs(d)<1e-7,fz((t0+t1)/2),r)
W_=np.array([1.,0]);CW,CG=13/29,4/29
def unpack(z,k):
    kap=z[0]; g=np.exp(z[1:1+k]-z[1:1+k].max()); xi=np.r_[0,np.cumsum(g)/g.sum()]; xi[-1]=1
    return kap,xi,z[1+k:2+2*k],z[2+2*k:3+3*k]
def stripcost(U,kap,xi,s0,s1,parts=False):
    k=len(xi)-1; h=np.array([kap,1.]); nu=nrm(U)
    # coordinates of direction U in basis (w,h): U = a w + b h
    b=U[:,1]; a=U[:,0]-kap*b
    F=np.zeros(len(U))
    for i in range(k):
        L=xi[i+1]-xi[i]
        if L<1e-12: continue
        # triangles (i,0),(i+1,0),(i,1) and (i+1,0),(i+1,1),(i,1)
        p0=(s0[i+1]-s0[i])/L; q0=s1[i]-s0[i]; p1=(s1[i+1]-s1[i])/L; q1=s1[i+1]-s0[i+1]
        F+=L/2*(np.sqrt(nu**2+D*(a*p0+b*q0)**2)+np.sqrt(nu**2+D*(a*p1+b*q1)**2))
    # closing jump, breakpoints: xi and xi-kap mod 1
    br=np.unique(np.r_[xi,np.mod(xi-kap,1.)]); br=br[(br>=0)&(br<=1)]; br=np.unique(np.r_[0,br,1])
    l,r=br[:-1],br[1:]; keep=r-l>1e-11; l,r=l[keep],r[keep]; m=(l+r)/2; fl=np.floor(m+kap)
    f=lambda x:np.interp(x,xi,s1)-np.interp(x+kap-fl,xi,s0)-CG-CW*fl
    J=np.sum((r-l)*mz(f(l),f(r)))
    Js=mz(s0[-1]-s0[0]-CW,s1[-1]-s1[0]-CW)
    F=F+RD*(J*np.abs(b)+Js*np.abs(a))
    return (F,J,Js) if parts else F
