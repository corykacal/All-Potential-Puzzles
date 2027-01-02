import numpy as np
from scipy.special import ellipe,ellipk
from scipy.integrate import quad
from math import *
def Phi(r): return 2/pi*sqrt(1+r*r)*ellipe(r*r/(1+r*r))
def dPhi(r):
    if r<1e-6: return r/2
    # d/dr of (2/pi)∫sqrt(1+r²cos²) = (2/pi)(1/r)*(sqrt(1+r²)E - K/sqrt(1+r²))
    m=r*r/(1+r*r); return 2/pi/r*(sqrt(1+r*r)*ellipe(m)-ellipk(m)/sqrt(1+r*r))
def w(t): return quad(lambda s:dPhi(1/tan(s)),0,min(t,pi/2))[0]
def F(t):
    if t>=pi/2: return w(pi/2)+1
    if t<=1e-9:return 0
    r=1/tan(t); return w(t)-dPhi(r)*r+Phi(r)
def H(a):
    T=acos(1-a/2/pi); return quad(lambda t:F(t)*2*pi*sin(t),0,T,epsabs=1e-8)[0]
def K(a): 
    T=acos(1-a/2/pi); return quad(lambda t:(Phi((cos(t)-cos(T))/sin(t))-1)*2*pi*sin(t),1e-12,T)[0]
W=2*H(2*pi)
print("W",W/4/pi, "K",(2*K(2*pi))/4/pi+1, "double",K(4*pi)/4/pi+1, "w(pi/2)",w(pi/2))
A3=3*H(4*pi/3);print("3H",A3/4/pi,"3K",3*K(4*pi/3)/4/pi+1,"delta",(W-A3)/2/pi)
for t in np.linspace(0,pi/2,17): print(round(t,3),w(t),F(t))
