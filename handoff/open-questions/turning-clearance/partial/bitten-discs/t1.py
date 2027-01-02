import math,random
pi=math.pi
def par(k,e): # R=1,D=k,rho=1+e
    q=((1+e)**2-1)/(4*k); cm=(1+k*k-(1+e)**2)/(2*k); m=math.acos(cm); f=math.acos(k/2)
    r=2*math.asin(math.sqrt(q/(k-1))); return q,m,f,r
def g(a,k,q,m):
    s=math.sin(a/2); x=q/s-k*s
    if x<-1: return -9
    return m+a/2+math.asin(min(1,x))
worst=9;wc=9;bad=0
for _ in range(400000):
    k=random.uniform(math.sqrt(2),2); e=random.random()**2*(math.sqrt(k*k-1)-1)
    q,m,f,r=par(k,e); t=m-f
    assert r<=m+1e-9
    if m>pi/2: continue
    a=random.uniform(t,r) if random.random()<.8 else t+(r-t)*random.random()**4
    if a<=1e-6: continue
    b=g(a,k,q,m)
    v=g(b,k,q,m)-a
    if v<worst: worst=v; arg=(k,e,math.degrees(a),math.degrees(b),math.degrees(m),math.degrees(r))
    S=(b+a)/2;dl=(b-a)/2
    c=2*math.cos(dl)*math.sin(m)-math.sin(S)*(k-math.cos(m))-math.cos(S)*math.sin(m)
    if c<wc: wc=c; arg2=(k,e,a,b,m,r)
print(worst,arg); print(wc,arg2)
# elbow
R=28;D=50.75;e=.8
k=D/R;q,m,f,r=par(k,e/R);print([math.degrees(x) for x in (m,f,r)],q)
best=min((math.degrees(x+g(x,k,q,m)),math.degrees(x)) for x in [ (m-f)+i*(r+.1-(m-f))/5000 for i in range(5001)])
print("ring threshold",best,math.degrees(m+r))
