# Forty-digit solution of the optimality system for the generator (2,3,4). Needs mpmath. Exploratory, floating point.
from mpmath import mp,mpf,sqrt,cos,sin,findroot,matrix,pi,findpoly,identify
mp.dps=40
D=29
# free norm: u = a w + b g ; gram of projected lattice
W=(1,1,2);G=(0,0,1);V=(2,3,4)
dot=lambda p,q:sum(x*y for x,y in zip(p,q))
ww=mpf(dot(W,W))-mpf(dot(W,V))**2/D; wg=mpf(dot(W,G))-mpf(dot(W,V)*dot(G,V))/D; gg=mpf(1)-mpf(16)/D
print(ww*D,wg*D,gg*D)
cov=[(mpf(13)/D+k,mpf(4)/D+l) for k,l in ((0,0),(0,1),(-1,-1))]
def f(i,r): # r=b/a with a=1 : ratio
    return sqrt(1+D*(cov[i][0]+cov[i][1]*r)**2/(ww+2*wg*r+gg*r*r))
def df(i,r): return mp.diff(lambda x:f(i,x),r)
def sys(r1,r2,m,p0,p1,R):
    p2=1-p0-p1;p=(p0,p1,p2);F=[m*f(i,r1)+(1-m)*f(i,r2)-R for i in range(3)]
    return F+[sum(p[i]*df(i,r1) for i in range(3)),sum(p[i]*df(i,r2) for i in range(3)),sum(p[i]*f(i,r1) for i in range(3))-R]
s=findroot(sys,(mpf('-.0025'),mpf('-.7084'),mpf('.776'),mpf('.596'),mpf('.39'),mpf('5.917')))
print(s)
for i in range(3): print([mp.nstr(f(i,r),12) for r in (s[0],s[1])])
