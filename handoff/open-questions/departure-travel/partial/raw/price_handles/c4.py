import random,math,sys
sys.path.insert(0,'/root/app/lab')
from test_two_sliders import *
th=math.log(2)/math.log(6);L=math.log
fe={"AB":1,"BC":1,"CD":1,"DA":2,"BF":1,"FG":1,"GA":1/3}
worst=9;pm=0
for r in (0,1):
  be=2*r/L(6);a=dict(A=0,B=r*th/2,C=r*th,F=r*th,D=1.5*r*th,G=1.5*r*th-r)
  def psi(X,x): return float(POT[X])*x+be*L(x)+a[X]-r
  for _ in range(200000):
    e=random.choice(FORWARD);X,Y=e
    def rp(c):
        u,v=sorted((random.random(),random.random()));u=random.choice((0,1,u));v=random.choice((u,1,max(u,v)))
        lo,hi=SHAPE[c][3];w=v-u;x=lo*(u+w)+hi*(1-v) ;return x,[float(t) for t in seat(c,x,w)]
    x,p=rp(X);y,q=rp(Y)
    if random.random()<.4:
        y=x*fe[e]
        if not SHAPE[Y][3][0]<=y<=SHAPE[Y][3][1]: continue
        p=[float(t) for t in seat(X,x)];q=[float(t) for t in seat(Y,y)]
    m=STEP[e]+r*('G' in e)
    err=(2/3 if e=='FG' else 2)*abs(y-x*fe[e])
    lhs=m-dist(p,q)-(100+r*th/2); rhs=psi(X,x)-psi(Y,y)-(1-be/2)*err
    worst=min(worst,rhs-lhs);pm=max(pm,abs(psi(X,x)))
print(worst,pm)
