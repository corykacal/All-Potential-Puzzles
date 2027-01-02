"""Referee R4. Observation on Section 2 (outside task R4): the controls need charts extending past the closed cube."""
# Section 2, "Controls": x -> x+f(x)v in the chart, identity elsewhere. Continuity at the frontier of U_j is claimed from "vanishes at the edge".
# Bad semialgebraic chart near the edge point (2,0): a=2-x1, b=x2, chart inverse h(a,b)=(b/rho, rho), rho=sqrt(a^2+b^2) (a blow-up of that point).
# Its image in the plane is {|X|<1, Y>0} near Y=0; the frontier contains the whole segment [-1,1] x {0}, where T should be the identity.
import math
v=(0.5,0.8)
h=lambda a,b:(b/math.hypot(a,b),math.hypot(a,b))
for q in (0.0,0.7):
    for e in (1e-1,1e-3,1e-6):
        a,b=e,q*e                       # approach the edge point along the ray b=q a
        f=a/2                           # f=1-|x|_inf/2 near this edge
        A,B=a-f*v[0],b+f*v[1]
        P,R=h(a,b),h(A,B); print(f"ray b={q}a, distance {e:.0e}: point {P[0]:.4f} -> {R[0]:.4f}, jump {abs(P[0]-R[0]):.4f}")
