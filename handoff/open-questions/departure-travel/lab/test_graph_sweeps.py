"""Numerical checks for research/departure/graph_sweeps.md. Standard library, about a second.

The device reads [r; q(v)^-1 P q(v), h] from P on the two-sphere and a point
(r, r v, r h, e) of a round-sided seven-sphere. These are floating-point samples,
not a proof of the lifting theorem.
"""
import math
import random
from unittest import TestCase, main

I = (0.0, 1.0, 0.0, 0.0)
ONE = (1.0, 0.0, 0.0, 0.0)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def inv(x):
    return (x[0], -x[1], -x[2], -x[3])


def dist(x, y):
    return math.dist(x, y)


def unit(x):
    n = math.hypot(*x)
    return tuple(a/n for a in x)


def hopf(x):
    return mul(mul(inv(x), I), x)


def q(v):
    s = min(1.0, sum(a*a for a in v))
    c = 2*math.sqrt(1-s)
    return (2*s-1, c*v[0], c*v[1], c*v[2])


def q_inverse(x):
    """The one point of the open ball over x, for x different from 1."""
    c = 2*math.sqrt((1-x[0])/2)
    return tuple(a/c for a in x[1:])


def read(P, v):
    return mul(mul(inv(q(v)), P), q(v))


def profile(r, V, eta):
    return min(1-r, r-math.hypot(*V), r-abs(eta))


def phase(a):
    return (math.cos(a), math.sin(a), 0.0, 0.0)


def bump(x, y):
    """A degree-one map of the unit square to the sphere, constant on the boundary."""
    a, b = 2*x-1, 2*y-1
    rho = max(abs(a), abs(b))
    w = math.hypot(a, b) or 1.0
    z, k = -math.cos(math.pi*rho), math.sin(math.pi*rho)
    # The boundary goes to (0, 0, 1), which is the quaternion k.
    return (0.0, k*a/w, k*b/w, z)


def transport(b, p, new):
    """Move b over p to a pose over the nearby direction new."""
    pn = mul(p, new)
    return mul(b, unit((1-pn[0], -pn[1], -pn[2], -pn[3])))


def columns(nx, ny):
    """Hopf lifts of the bump along vertical lines from one fixed pose over k."""
    start = unit((1.0, 0.0, 1.0, 0.0))
    if dist(hopf(start), (0, 0, 0, 1)) > 1e-9:
        start = unit((1.0, 0.0, -1.0, 0.0))
    assert dist(hopf(start), (0, 0, 0, 1)) < 1e-9
    out = []
    for i in range(nx+1):
        b, p, col = start, bump(i/nx, 0), [start]
        for j in range(1, ny+1):
            new = bump(i/nx, j/ny)
            b, p = transport(b, p, new), new
            col.append(b)
        out.append(col)
    return start, out


def phases(start, cols):
    """Unwrapped angle a with last pose = exp(i a) start, along the top edge."""
    angles = [0.0]
    for col in cols[1:]:
        z = mul(col[-1], inv(start))
        assert abs(z[2])+abs(z[3]) < 1e-6
        a = math.atan2(z[1], z[0])
        a += 2*math.pi*round((angles[-1]-a)/(2*math.pi))
        assert abs(a-angles[-1]) < 1
        angles.append(a)
    return angles


class GraphSweeps(TestCase):
    def test_ball_to_group(self):
        rng = random.Random(1)
        for _ in range(3000):
            v = tuple(rng.gauss(0, 1) for _ in range(3))
            R, n = rng.random(), math.hypot(*v)
            v = tuple(R*a/n for a in v)
            x = q(v)
            self.assertAlmostEqual(math.hypot(*x), 1)
            self.assertAlmostEqual(dist(x, ONE), 2*math.sqrt(1-R*R))
            if R < .999:
                self.assertLess(dist(q_inverse(x), v), 1e-6)
            # Reading of H(b q^-1) with moves v is H(b).
            b = unit(tuple(rng.gauss(0, 1) for _ in range(4)))
            self.assertLess(dist(read(hopf(mul(b, inv(x))), v), hopf(b)), 1e-9)

    def test_source_is_boundary_of_convex_body(self):
        rng = random.Random(2)

        def point():
            r = rng.random()
            V = tuple(r*rng.uniform(-.57, .57) for _ in range(3))
            return r, V, r*rng.uniform(-1, 1)
        for _ in range(3000):
            a, b = point(), point()
            t = rng.random()
            m = (a[0]*t+b[0]*(1-t),
                 tuple(x*t+y*(1-t) for x, y in zip(a[1], b[1])), a[2]*t+b[2]*(1-t))
            self.assertGreaterEqual(profile(*m)+1e-12, t*profile(*a)+(1-t)*profile(*b))

    def test_circle_keeps_a_winding_and_arc_loses_it(self):
        nx, ny = 120, 120
        start, cols = columns(nx, ny)
        angles = phases(start, cols)
        # On a circle both ends are one pose, so this turn can never be removed.
        self.assertAlmostEqual(abs(angles[-1])/(2*math.pi), 1, places=6)
        # On an arc the turn is spread over each column and the top is constant.
        closest = 2.0
        for turns in (0, 1, 7):
            for i, col in enumerate(cols):
                total = angles[i]+turns*angles[-1]
                for j, b in enumerate(col):
                    b = mul(phase(-total*j/ny), b)
                    p = bump(i/nx, j/ny)
                    self.assertLess(dist(hopf(b), p), 1e-9)
                    closest = min(closest, dist(b, ONE))
                    if dist(b, ONE) > 1e-3:
                        v = q_inverse(b)          # Hold P = H(1) = i fixed.
                        self.assertLess(dist(read(I, v), p), 1e-9)
                self.assertLess(dist(b, start), 1e-6)
        self.assertGreater(closest, 0)


if __name__ == "__main__":
    main()
