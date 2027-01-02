from a import Phi,dPhi,W
from math import *
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import gamma
g=lambda r:2*pi*sin(r)*(Phi(1/tan(r))-1) if r>1e-9 else 4
Gt=lambda r:quad(g,0,r)[0]
W1=W-4*pi
print(W1,2*Gt(pi/2), W/4/pi, gamma(.25)**4/16/pi**2+4*pi**2/gamma(.25)**4)
print("D(pi)",quad(lambda q:4*cos(q)*g(q),0,pi/2)[0],4*pi*(pi/2-1))
N=lambda t:quad(lambda q:(4*cos(q)-2)*g(q),t,pi/2)[0]
ts=brentq(N,0.3,1.4);print("tau*",ts,"x*",pi/2-ts)
for x in [.05,.1,.2,.3,.4,.45,.5,.55,.6,.65,.7,.75]:
    t=pi/2-x; loss=2*(Gt(pi/2)-Gt(t)); y1=brentq(lambda y:Gt(y)-loss,0,1)
    print(x,N(t),"2h",loss,"y1",y1,"G/y",loss/y1,"wF crude",2*dPhi(tan(x))*4*pi*sin(x),"tight",2*2*g(t))
print("N(.86)",N(.86),"N(pi/3)",N(pi/3),"G(.02)/.02",Gt(.02)/.02,"g(.85)",g(.85))
def rate(t,q):
    r=1/tan(t); wp=dPhi(r); ps=wp*r-Phi(r)
    om=lambda r_:acos(min(1,tan(q)/tan(r_)))/pi
    F=4*pi*(cos(t)+quad(lambda r_:om(r_)*sin(r_),q,t)[0]); L=4*pi*sin(t)*(1-om(t))
    return wp*F-(1+ps)*L
for q in (.85,1.0,1.2): print(q,[round(rate(q+(pi/2-q)*k/16,q),4) for k in range(1,17)],2*g(q))
