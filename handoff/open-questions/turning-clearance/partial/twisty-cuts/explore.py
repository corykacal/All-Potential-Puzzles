import math,sys,random
from math import sin,cos,pi,acos,sqrt
def rot(ax,t):
    x,y,z=ax;c=cos(t);s=sin(t);C=1-c
    return ((c+x*x*C,x*y*C-z*s,x*z*C+y*s),(y*x*C+z*s,c+y*y*C,y*z*C-x*s),(z*x*C-y*s,z*y*C+x*s,c+z*z*C))
def mv(M,v): return tuple(M[i][0]*v[0]+M[i][1]*v[1]+M[i][2]*v[2] for i in range(3))
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
# direct orbit check, perpendicular thirds
def orbit(p,c,X,Y,A,B,lim):
    seen={};st=[p];k=lambda q:(round(q[0]*1e7),round(q[1]*1e7),round(q[2]*1e7))
    seen[k(p)]=p
    while st and len(seen)<lim:
        q=st.pop()
        for ax,M in ((X,A),(Y,B)):
            if dot(q,ax)>=c:
                r=mv(M,q);kk=k(r)
                if kk not in seen: seen[kk]=r;st.append(r)
    return len(seen)
def test(n,m,alpha,th,N=3000,lim=3000,near=None):
    X=(1,0,0);Y=(cos(alpha),sin(alpha),0)
    A=rot(X,2*pi/n);B=rot(Y,2*pi/m);best=0
    for _ in range(N):
        while 1:
            p=[random.gauss(0,1) for _ in range(3)]
            r=sqrt(dot(p,p));p=tuple(t/r for t in p)
            if max(dot(p,X),dot(p,Y))>=cos(th):break
        best=max(best,orbit(p,cos(th),X,Y,A,B,lim))
        if best>=lim:break
    return best
d=pi/180
if __name__=='__main__':
    for n in (3,5,6,7):
        R=math.atan(1/cos(pi/n))
        print(n,R/d,[(x,test(n,n,pi/2,R+x*d)) for x in(-1,-.1,-.01,0.5,1,2)])
