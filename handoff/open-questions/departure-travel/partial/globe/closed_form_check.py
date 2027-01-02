# Symbolic check used for the Gamma-function form of the factor in research/travel/frame_exact.md. Needs sympy.
from sympy import *
m=symbols('m'); K,E=symbols('K E')
Kp=(E-(1-m)*K)/(2*m*(1-m)); Ep=(E-K)/(2*m)
# find a,b,c polys deg<=2: d/dm[(aK^2+bKE+cE^2)/sqrt(m(1-m))] = -K^2 (1-2m)/(4 (m(1-m))^(3/2))
co=symbols('a0:3 b0:3 c0:3'); a,b,c=[sum(co[3*j+i]*m**i for i in range(3)) for j in range(3)]
Q=a*K**2+b*K*E+c*E**2; r=m*(1-m)
lhs=diff(Q,m)+diff(Q,K)*Kp+diff(Q,E)*Ep - Q*(1-2*m)/(2*r)
eq=Poly(expand(simplify((lhs + K**2*(1-2*m)/(4*r))*4*r)),m,K,E).coeffs()
print(solve(eq,co,dict=True))
