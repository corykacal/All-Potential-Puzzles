"""Numerical certificates and contact checks for research/tilt/tilt_turn.md."""
from itertools import combinations, permutations, product
from math import cos, dist, hypot, isfinite, pi, sin, sqrt
import unittest


def certificate(*, P, B, a, r, s, eta, L, n):
    """Return minimum forward speed, unused transverse margin and required dwell."""
    if not all(isfinite(v) for v in (P, B, a, r, s, eta, L)):
        raise ValueError("Expected finite dimensions and bounds")
    if not (P > 2*B+2*r and B > 2*a+2*r and a > r > 0):
        raise ValueError("Invalid bead or chamber dimensions")
    c, d = s/3-eta, B-sqrt(2)*r
    if min(eta, L) < 0 or c <= 0 or type(n) is not int or n < 0:
        raise ValueError("Invalid drive bounds or run length")
    slack = min(P/2-d, B-2*a)-L-eta*P/c
    if slack <= 0:
        raise ValueError("Insufficient transverse margin")
    return c, slack, (n*P+2*d+L)/c


AXES = (1, -1, 2, -2, 3, -3)


def unit(axis):
    return tuple((1 if axis > 0 else -1) if abs(axis) == i else 0 for i in (1, 2, 3))


def turn(old, new, u):
    """Signed axes 1..3 and elapsed fraction u. Unit vector with smooth endpoint rates."""
    if old not in AXES or new not in AXES or not 0 <= u <= 1:
        raise ValueError("Expected two signed axes and a fraction in [0,1]")
    if old == new or u == 0:
        return unit(old)
    if u == 1:
        return unit(new)
    via = new if old != -new else abs(old) % 3+1
    angle = (pi/2 if via == new else pi)*u*u*(3-2*u)
    return tuple(cos(angle)*a+sin(angle)*b for a, b in zip(unit(old), unit(via)))


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def sign(x):
    return (x > 0)-(x < 0)


def contacts(p, ports, B, a, r):
    """Project onto each wedge using a clipped interval on its sloping face."""
    active = []
    for i, j in combinations(range(3), 2):
        for u, v in product((-1, 1), repeat=2):
            x, y = u*p[i], v*p[j]
            xmin = a if v*(j+1) in ports else -float("inf")
            ymin = a if u*(i+1) in ports else -float("inf")
            X, Y = max(x, xmin), max(y, ymin)
            if X+Y < B:
                X = min(max((x-y+B)/2, xmin), B-ymin)
                Y = B-X
            length = hypot(X-x, Y-y)
            if length < r-1e-9:
                raise ValueError("Sample lies inside an obstacle")
            if length <= r+1e-9:
                normal = [0., 0., 0.]
                normal[i], normal[j] = u*(X-x)/length, v*(Y-y)/length
                active.append(normal)
    return active


def projected(f, normals):
    """Enumerate all possible active subspaces in three dimensions."""
    options = [f, (0, 0, 0)]
    for n in normals:
        options.append(tuple(x-dot(n, f)*y for x, y in zip(f, n)))
    for u, v in combinations(normals, 2):
        z = [u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3)]
        if dot(z, z) > 1e-15:
            options.append(tuple(t*dot(z, f)/dot(z, z) for t in z))
    return min((q for q in options if all(dot(n, q) <= 1e-9 for n in normals)),
               key=lambda q: dist(q, f))


def samples(ports, P, B, a, r):
    d = B-sqrt(2)*r
    for i, j, k in permutations(range(3)):
        for u, v in product((-1, 1), repeat=2):
            for t in (0, 0.5, 1):
                p = [0, 0, 0]
                p[i], p[j] = u*d*(1-t), v*d*t
                yield p
            if u*(i+1) not in ports:
                continue
            for theta in (0, pi/8, pi/4):
                p = [0, 0, 0]
                p[i], p[j] = u*(B-a-r*sin(theta)), v*(a-r*cos(theta))
                for z in (0, abs(p[j]), -abs(p[j])):
                    p[k] = z
                    yield p
            yield [u*P/2 if t == i else v*(a-r) for t in range(3)]


GEOMETRY = dict(P=10, B=4, a=1.25, r=0.5)


class TiltTurn(unittest.TestCase):
    def test_all_rotations(self):
        for old, new in product(AXES, repeat=2):
            directions = [turn(old, new, i/64) for i in range(65)]
            self.assertEqual((directions[0], directions[-1]), (unit(old), unit(new)))
            for u, v in zip(directions, directions[1:]):
                self.assertAlmostEqual(hypot(*v), 1)
                self.assertLessEqual(dist(u, v), 1.5*pi/64)
            if old == -new:
                self.assertAlmostEqual(dot(directions[0], directions[32]), 0)

    def test_margins(self):
        self.assertLess(2*1.05*sin(pi/360), .02)
        args = dict(**GEOMETRY, s=.95, eta=.02, L=1.05*.4, n=5)
        c, slack, dwell = certificate(**args)
        self.assertAlmostEqual(c, .29666666666666663)
        self.assertAlmostEqual(slack, .40584269662921346)
        self.assertAlmostEqual(dwell, 192.15433630660758)
        for n in (0, 1, 10**6):
            self.assertEqual(certificate(**(args | dict(n=n)))[:2], (c, slack))
        for bad in (dict(n=-1), dict(L=1.5), dict(s=0), dict(eta=.04),
                    dict(P=9), dict(B=3.5), dict(a=.5), dict(s=float("inf"))):
            with self.assertRaises(ValueError):
                certificate(**(args | bad))

    def test_contact_directions(self):
        P, B, a, r = (GEOMETRY[k] for k in ("P", "B", "a", "r"))
        d = B-sqrt(2)*r
        for mask in range(64):
            ports = {v for i, v in enumerate(AXES) if (mask >> i) & 1}
            for p in samples(ports, **GEOMETRY):
                normals = contacts(p, ports, B, a, r)
                signs = tuple(map(sign, p))
                for n in normals:
                    self.assertGreaterEqual(dot(n, signs)+1e-9, hypot(*signs)/2)
                    self.assertTrue(all(x*y >= -1e-9 for x, y in zip(n, p)))
                if any(abs(t) >= B-a-r and sign(t)*i in ports
                       for i, t in enumerate(p[1:], 2)):
                    continue
                if p[0] == d and 1 not in ports:
                    self.assertAlmostEqual(hypot(*projected((.95, .01, -.01), normals)), 0)
                    continue
                tangent = (1, -signs[1], -signs[2])
                self.assertTrue(all(dot(n, tangent) <= 1e-9 for n in normals))
                self.assertGreaterEqual(projected(unit(1), normals)[0]+1e-9, 1/3)

    def test_corner_and_wrong_tube(self):
        d = 4-sqrt(2)*.5
        corner = contacts((2*d/3, d/3, d/3), set(), 4, 1.25, .5)
        self.assertAlmostEqual(projected(unit(1), corner)[0], 1/3)
        side = contacts((.75, 5, 0), {2}, 4, 1.25, .5)
        self.assertAlmostEqual(projected(unit(1), side)[0], 0)

    def test_slow_reversal_window(self):
        # Constant angular speed, unlike the smooth ramp in turn().
        d = 4-sqrt(2)*.5
        T = 752
        self.assertGreater(T/(3*pi)/6, 10+d)
        for theta in (pi/2-1/6, pi/2+1/6):
            self.assertLess(dist((cos(theta), 0, sin(theta)), unit(3)), 1/6)


if __name__ == "__main__":
    unittest.main()
