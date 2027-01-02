"""The sentence "displacement ... vanishes at the edge, so this is a homeomorphism" in the paragraph
"Controls" of departure_criterion.md needs a hypothesis on the charts.

Explicit semialgebraic chart phi: U -> (-2,2)^2 of an open set U of the plane (put it inside any chart of any surface)
for which T_v, extended by the identity off U, is NOT continuous.

  half disc H = {(d,y): d>0, d^2+y^2<1}      psi(d,y) = (r, y/r), r = sqrt(d^2+y^2)      U = psi(H) = (0,1) x (-1,1).
psi is a semialgebraic homeomorphism H -> U, but it blows the edge point (0,0) of H up to the edge segment {0}x[-1,1] of U.
Identify H with the cube (-2,2)^2 by a homeomorphism b of the CLOSED sets which near (0,0) is d = x1+2, y = x2, so that the
bad behaviour comes from psi alone.  Near that point f(x) = 1-|x|_inf/2 = d/2, hence T_v(d,y) = (d + d v1/2, y + d v2/2)."""
import numpy as np


def b(x):
    """(-2,2)^2 -> H, bi-Lipschitz on the closed square, equal to (x1+2, x2) near (-2,0). Radial rescaling about (-2,0):
    the ray from (-2,0) leaves the closed square at distance R(x), and is kept fixed up to 1/4 then compressed to length 1."""
    p = np.array([x[0] + 2.0, x[1]])
    r = np.hypot(*p)
    if r < 1e-300:
        return p
    u = p / r
    R = min([4 / u[0]] if u[0] > 1e-300 else [np.inf])
    if abs(u[1]) > 1e-300:
        R = min(R, 2 / abs(u[1]))
    s = r if r <= 0.25 else 0.25 + (r - 0.25) * 0.75 / (R - 0.25)
    return u * s


def psi(h):
    r = np.hypot(*h)
    return np.array([r, h[1] / r])


def T(x, v):
    return x + (1 - np.max(np.abs(x)) / 2) * np.array(v)


v = (0.0, 0.5)
print("points (r,0) of U tending to the edge point (0,0) of U, and their images under T_v, v =", v)
last = None
for r in [1e-1, 1e-2, 1e-4, 1e-8, 1e-12]:
    x = np.array([-2.0 + r, 0.0])
    P, Q = psi(b(x)), psi(b(T(x, v)))
    last = Q
    print("  point (%.1e, %+.4f)  ->  image (%.1e, %+.4f)   distance moved %.4f" % (*P, *Q, np.hypot(*(P - Q))))
print("limit of the image should be (0,0) if the identity extension were continuous; it is (0, 1/sqrt(17)) =",
      round(1 / np.sqrt(17), 4))
assert abs(last[1] - 1 / np.sqrt(17)) < 1e-3 and last[0] < 1e-9
# sanity: the map T_v itself is a fine self-homeomorphism of the open cube (that part of the sentence is correct)
rng = np.random.default_rng(0)
for _ in range(20000):
    x, y = rng.uniform(-2, 2, 2), rng.uniform(-2, 2, 2)
    w = rng.uniform(-1, 1, 2)
    assert np.max(np.abs(T(x, w))) < 2
    assert np.max(np.abs(T(x, w) - T(y, w))) >= 0.5 * np.max(np.abs(x - y)) - 1e-12
print("T_v maps the open cube into itself and is expanding by at least 1/2: OK on 20000 random pairs")
