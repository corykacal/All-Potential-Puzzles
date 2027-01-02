# Cost of a program that is affine on a hexagonal cell and torn along its edges. Exploratory, floating point.
import numpy as np, itertools
from scipy.optimize import linprog, minimize
D=29;RD=np.sqrt(29.)
Gm=np.array([[5,6],[6,13]])/29.   # gram of (w,g)
c0=np.array([13,4])/29.
AR=1/RD                          # area of torus
cr=lambda p,q:(p[...,0]*q[...,1]-p[...,1]*q[...,0])*AR   # metric cross product in (w,g) coords
nrm=lambda u:np.sqrt(np.einsum('...i,ij,...j',u,Gm,u))
def dirs(n,lo=0,hi=np.pi):
    th=np.linspace(lo,hi,n,endpoint=False); L=np.linalg.cholesky(Gm).T  # Gm=L^T L
    return np.linalg.solve(L,np.array([np.cos(th),np.sin(th)])).T
fz=lambda x:np.abs(x-np.round(x))
BAS=[]
for a in itertools.product(range(-3,4),repeat=2):
    for b in itertools.product(range(-3,4),repeat=2):
        if a[0]*b[1]-a[1]*b[0]==1 and max(nrm(np.array(a,float)),nrm(np.array(b,float)))<1.3: BAS.append((np.array(a,float),np.array(b,float)))
def cell(bas,e2):
    la,lb=bas; e1=lb-e2; e3=la-e2
    return e1,e2,e3
def valid(bas,e2):
    e1,e2,e3=cell(bas,e2); s=[cr(e1,e2),cr(e2,e3),cr(e1,e3)]
    return min(s)>=-1e-9 or max(s)<=1e-9
def cost(U,w0,bas,e2):
    la,lb=bas; e1,e2,e3=cell(bas,e2)
    f=np.sqrt(nrm(U)**2+D*(U@w0)**2)
    for e,l in ((e1,la),(e2,la-lb),(e3,lb)): f=f+RD/AR*fz(c0@l-w0@l)*np.abs(cr(e,U))
    return f
