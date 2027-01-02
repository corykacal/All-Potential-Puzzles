"""Numerical sanity check only (not a proof): on round S^m in R^(m+1), the energy r*sum d(x_{i-1},x_i)^2 of
broken geodesics with both ends fixed has, at the unbroken geodesic of length l, (m-1)*floor(l/pi) negative directions."""
import numpy as np
def energy(v,base,T,a,b,r):
    pts=[a]
    for i in range(r-1):
        w=base[i]+T[i]@v[i]; pts.append(w/np.linalg.norm(w))
    pts.append(b)
    return r*sum(2*0+np.arctan2(np.linalg.norm(p-(p@q)*q),p@q)**2 for p,q in zip(pts,pts[1:]))
def index(m,l,r):
    P=[np.eye(m+1)[0]*np.cos(l*i/r)+np.eye(m+1)[1]*np.sin(l*i/r) for i in range(r+1)]
    base=P[1:-1]; T=[np.linalg.svd(p[None])[2][1:].T for p in base]
    n=m*(r-1); h=2e-4
    f=lambda z:energy(z.reshape(r-1,m),base,T,P[0],P[-1],r)
    I=np.eye(n)*h; H=np.zeros((n,n)); z=np.zeros(n)
    for i in range(n):
        for j in range(i+1):
            H[i,j]=H[j,i]=(f(I[i]+I[j])-f(I[i]-I[j])-f(I[j]-I[i])+f(-I[i]-I[j]))/(4*h*h)
    g=max(abs(f(I[i])-f(-I[i]))/(2*h) for i in range(n))
    return int((np.linalg.eigvalsh(H)<-1e-3).sum()),g
for m in (2,3,4):
    for l in (2.5,4.0,5.5,7.0,8.5):
        k,g=index(m,l,9); e=(m-1)*int(l//np.pi)
        print(m,l,"index",k,"expected",e,"gradient",f"{g:.1e}"); assert k==e and g<1e-4
print("all agree")
