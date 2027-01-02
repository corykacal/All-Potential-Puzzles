"""Shapes for the kraken: tentacles that follow a circle, a small ship, a sea with ring grooves. Sizes in mm, z=0 is the sea."""
import sys; sys.path.insert(0, __import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import *

def sect(w, h, z0=0.0, n=14):
    "cross section points (u across, z up): flat bottom, round top"
    a = np.linspace(0, math.pi, n)
    return [(w/2*math.cos(t)*(1 if True else 0), z0+h*.35+h*.65*math.sin(t)**.9) for t in a]+[(-w/2, z0), (w/2, z0)]

def sweep_arc(R, a0, a1, wf, hf, zf, step=3.0, lane=None):
    """Solid that follows a circle about the origin from angle a0 to a1 (degrees). wf,hf,zf give width, height and
    underside as functions of the distance s in mm from the a1 end (the head)."""
    n = max(3, int(abs(a1-a0)*math.pi/180*R/step)); rings = []
    L = abs(a1-a0)*math.pi/180*R
    for k in range(n+1):
        a = math.radians(a0+(a1-a0)*k/n); s = L*(1-k/n)
        w, h, z = wf(s, L), hf(s, L), zf(s, L)
        r0 = R+(lane(s, L) if lane else 0)
        rings.append([( (r0+u)*math.cos(a), (r0+u)*math.sin(a), q) for u, q in sect(w, h, z)])
    return join([Manifold.hull_points(np.array(rings[i]+rings[i+1])) for i in range(n)])

def smooth(x): x = max(0, min(1, x)); return x*x*(3-2*x)
