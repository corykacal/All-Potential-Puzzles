"""Sufficient rough-wall certificate and geometric checks for tilt_tolerance.md."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import atan, cos, dist, exp, hypot, isfinite, pi, sin, sqrt, tan
import unittest

if __package__:
    from .test_tilt_turn import AXES, contacts, dot, projected, samples, sign
else:
    from test_tilt_turn import AXES, contacts, dot, projected, samples, sign


@dataclass(frozen=True)
class Bound:
    forward_speed: float
    turn_slack: float
    port_slack: float
    tip_half_width: float
    hold: float


def certify(*, pitch, chamber, passage, radius, delta, L, s, eta, k, weight, edges):
    """Dimension pairs are lower and upper limits. Passage means half-width.

    Use one consistent system of length and time units. Failure means the
    inequalities do not certify the input. These computations use floats.
    """
    P0, P1 = pitch
    B0, B1 = chamber
    a0, a1 = passage
    r0, r1 = radius
    if not all(0 < lo <= hi and isfinite(hi)
               for lo, hi in (pitch, chamber, passage, radius)):
        raise ValueError("Expected positive finite dimension ranges")
    if (not all(isfinite(v) for v in (delta, L, s, eta, k, weight))
            or min(delta, L, eta) < 0 or type(edges) is not int or edges < 0):
        raise ValueError("Invalid error bounds or edge count")
    R, U = r0-delta, r1+delta
    sigma, kappa = sqrt(2)*delta, 2*sqrt(delta/r0)
    if not (R > 0 and a0 > U+sigma and B0 > 2*a1+2*U and P0 > 2*B1+2*U):
        raise ValueError("Insufficient geometric separation")
    g = hypot(1, weight)
    if (not 1 <= k <= 2 or not 0 <= weight <= 1
            or kappa*sqrt(1+2*k*k) > (k-1)/sqrt(2)
            or kappa*g > weight/sqrt(2)):
        raise ValueError("Insufficient angular margin")
    D, K = B1-sqrt(2)*R, B0-a1-U
    c = s/(1+2*k*k)-eta
    turn_slack = P0/2-D-L
    if min(c, turn_slack) <= 0:
        raise ValueError("Insufficient forward speed or turn clearance")
    A = 2*sigma+weight*D+g*L
    J = (1+weight)*(a1-R-sigma)
    port_slack = K-sigma-max(A, J)-g*eta*P1/c
    if port_slack <= 0:
        raise ValueError("Insufficient side-port margin")
    return Bound(c, turn_slack, port_slack, 3*sigma, (edges*P1+2*D+L)/c)


EXAMPLE = dict(pitch=(9.9, 10.1), chamber=(3.95, 4.05), passage=(1.2, 1.3),
               radius=(.49, .51), delta=.001, L=.42, s=.95, eta=.02, k=1.3,
               weight=.15, edges=5)


def minimum_weights(delta, r_min):
    """Exact analytic minima evaluated in floating point."""
    if not (0 <= delta < r_min and isfinite(r_min)):
        raise ValueError("Invalid error or bead radius")
    q = 4*delta/r_min
    if q > 1/18:
        raise ValueError("No weights pass both angular tests")
    return (1+sqrt(6*q-8*q*q))/(1-4*q), sqrt(2*q/(1-2*q))


def worst_dot(h, n, cosine):
    """Min h dot n' among unit n' whose dot with n is at least cosine."""
    a = dot(h, n)
    if -a >= cosine*hypot(*h):
        return -hypot(*h)
    return a*cosine-sqrt(max(0., (dot(h, h)-a*a)*(1-cosine**2)))


class TiltTolerance(unittest.TestCase):
    def test_example_rational_enclosure(self):
        # Independent outward bounds for the printed numerical claim.
        lo, hi = F(1414213, 10**6), F(1414214, 10**6)
        k, weight, g = F("1.30"), F(".15"), F("1.011188")
        self.assertTrue(lo**2 < 2 < hi**2 and 1+weight**2 < g**2)
        sigma = hi/1000
        R, U, kappa2 = F(".489"), F(".511"), F(".004")/F(".49")
        self.assertGreater(F("1.2"), U+sigma)
        self.assertGreater(F("3.95"), 2*F("1.3")+2*U)
        self.assertGreater(F("9.9"), 2*F("4.05")+2*U)
        self.assertLess(2*kappa2*(1+2*k*k), (k-1)**2)
        self.assertLess(2*kappa2*g*g, weight**2)
        D = F("4.05")-lo*R
        self.assertLess(D+F(".42"), F("4.95"))
        c = F(".95")/(1+2*k*k)-F(".02")
        A = 2*sigma+weight*D+g*F(".42")
        J = (1+weight)*(F("1.3")-R-lo/1000)
        margin = F("3.95")-F("1.3")-U-sigma-max(A, J)-g*F(".02")*F("10.1")/c
        self.assertGreater(c, F(".1968"))
        self.assertGreater(margin, F(".1688"))
        self.assertLess((F("50.5")+2*D+F(".42"))/c, 293)
        self.assertLess(3*sigma, F(".00425"))

    def test_example(self):
        b = certify(**EXAMPLE)
        self.assertAlmostEqual(b.forward_speed, .19689497716894974)
        self.assertAlmostEqual(b.port_slack, .16888607931945998)
        self.assertAlmostEqual(b.hold, 292.7291491369158)
        self.assertLess(b.tip_half_width, .00425)
        long = certify(**(EXAMPLE | dict(edges=10**6)))
        self.assertEqual(b.port_slack, long.port_slack)
        exact = certify(**(EXAMPLE | dict(delta=0, k=1, weight=0)))
        self.assertEqual(exact.tip_half_width, 0)
        self.assertAlmostEqual(exact.forward_speed, .95/3-.02)

    def test_optimized_error_bracket(self):
        # Both comparisons use rational upper or lower bounds throughout.
        root_lo, root_hi = F("1.414213"), F("1.414214")
        self.assertTrue(root_lo**2 < 2 < root_hi**2)
        for error, k, w, g, passes in [
                (F(".0017"), F("1.363"), F(".17"), F("1.01435"), True),
                (F(".0018"), F("1.374"), F(".174"), F("1.015"), False)]:
            q = 4*error/F(".49")
            positive = 1 if passes else -1
            self.assertGreater(positive*((k-1)**2-2*q*(1+2*k*k)), 0)
            self.assertGreater(positive*(w*w-2*q*(1+w*w)), 0)
            self.assertGreater(positive*(g*g-1-w*w), 0)
            best_k, best_w = minimum_weights(float(error), .49)
            self.assertEqual((best_k < k, best_w < w), (passes, passes))
            R, U = F(".49")-error, F(".51")+error
            sigma = (root_hi if passes else root_lo)*error
            D = F("4.05")-(root_lo if passes else root_hi)*R
            c = F(".95")/(1+2*k*k)-F(".02")
            K = F("3.95")-F("1.3")-U
            A = 2*sigma+w*D+g*F(".42")
            margin = K-sigma-A-g*F(".02")*F("10.1")/c
            if passes:
                self.assertGreater(F("1.2"), U+sigma)
                self.assertGreater(F("3.95"), 2*F("1.3")+2*U)
                self.assertGreater(F("9.9"), 2*F("4.05")+2*U)
                self.assertGreater(c, 0)
                self.assertLess(D+F(".42"), F("4.95"))
                self.assertGreater(A, (1+w)*(F("1.3")-R-root_lo*error))
                self.assertGreater(margin, F(".0047"))
            else:
                self.assertLess(margin, F("-.026"))

    def test_rejections(self):
        for bad in (dict(pitch=(10, 9)), dict(chamber=(3.6, 4.05)),
                    dict(passage=(.5, 1.3)), dict(radius=(0, .5)),
                    dict(delta=-1), dict(delta=.002), dict(eta=float("nan")),
                    dict(k=1.1), dict(weight=.1), dict(L=2), dict(s=.01),
                    dict(eta=.03), dict(edges=-1)):
            with self.assertRaises(ValueError, msg=str(bad)):
                certify(**(EXAMPLE | bad))

    def test_angular_caps(self):
        delta, k, weight = (EXAMPLE[t] for t in ("delta", "k", "weight"))
        sigma = sqrt(2)*delta
        cosine = 1-2*delta/EXAMPLE["radius"][0]
        K = EXAMPLE["chamber"][0]-EXAMPLE["passage"][1]-EXAMPLE["radius"][1]-delta
        for end in (0, 1):
            P, B, a, r = (EXAMPLE[t][end] for t in ("pitch", "chamber", "passage", "radius"))
            rho = r+(-delta if end == 0 else delta)
            for mask in range(64):
                ports = {v for i, v in enumerate(AXES) if (mask >> i) & 1}
                for p in samples(ports, P, B, a, rho):
                    normals = contacts(p, ports, B, a, rho)
                    retained = [sign(x) if abs(x) > sigma else 0 for x in p]
                    x, y, z = p
                    for n in normals:
                        self.assertGreater(worst_dot(retained, n, cosine), 0)
                    if any(abs(t) >= K and i*sign(t) in ports for i, t in ((2, y), (3, z))):
                        continue
                    W = max(0, abs(y)-sigma)+max(0, abs(z)-sigma)
                    if W > 2*sigma+1e-10:
                        for j in (2, -2, 3, -3):
                            h = [0]+[v*(1 if i*v == j else weight)
                                     for i, v in enumerate(retained[1:], 2)]
                            for n in normals:
                                self.assertGreaterEqual(worst_dot(h, n, cosine), -1e-10)
                    if 1 not in ports and x >= B-sqrt(2)*(r+delta)-sigma:
                        self.assertLessEqual(max(abs(y), abs(z)), 3*sigma+1e-10)
                        continue
                    reverse = (-1, k*retained[1], k*retained[2])
                    for n in normals:
                        self.assertGreaterEqual(worst_dot(reverse, n, cosine), -1e-10)

    def test_sharp_normal(self):
        # Use normal coordinates (distance along the normal, transverse).
        r = .5
        for delta in (.0001, .001, .01):
            a = 1-2*delta/r
            actual = (a, sqrt(1-a*a))
            tip = tuple(r*x for x in actual)
            self.assertAlmostEqual(hypot(*tip), r)
            self.assertAlmostEqual(r-delta-tip[0], delta)
            self.assertAlmostEqual(dist(actual, (1, 0)), 2*sqrt(delta/r))
            for t in (-delta, 0, delta):
                base = (tip[0]+2*delta, tip[1]+t)
                self.assertAlmostEqual(base[0], r)
                self.assertGreater(dot(actual, base), r)

    def test_shifted_planes(self):
        d = 4-sqrt(2)*.5
        n = 1/sqrt(2)
        drive = (1, 0, 0)
        face, opposite = (n, n, 0), (n, -n, 0)
        v = projected(drive, [face])
        self.assertLess(dist(v, (.5, -.5, 0)), 1e-12)
        for delta in (.001, .00001):
            shift = sqrt(2)*delta
            p = (d-shift+2*shift*v[0], 2*shift*v[1], 0)
            self.assertAlmostEqual(dot(face, p), d*n-delta)
            self.assertAlmostEqual(dot(opposite, p), d*n+delta)
            self.assertAlmostEqual(dist(p, (d, 0, 0)), shift)
            self.assertLess(hypot(*projected(drive, [face, opposite])), 1e-12)

    def test_nonstopping_arc(self):
        r, B = .5, 4
        for delta in (.001, .0001):
            d, alpha = B-sqrt(2)*r, delta/(8*B)
            x0 = d-delta/2-1
            self.assertLess(delta/2+B*(alpha**2+alpha), delta)
            self.assertLess(pi*sin(alpha/2)/2, .42)
            for time in (0, 1, 5, 20):
                theta = 2*atan(exp(-time)*tan(alpha/4))
                x, z = x0+cos(theta), sin(theta)
                self.assertLess(x+z, d)
                self.assertGreater(z, 0)
                for i in range(-10, 11):
                    a = i*alpha/10
                    self.assertLessEqual((x-x0)*cos(a)+z*sin(a), 1+1e-14)
                v = (sin(theta)**2, 0, -sin(theta)*cos(theta))
                self.assertGreater(hypot(*v), 0)
                for s in (-1, 1):
                    self.assertAlmostEqual(dot(v, (cos(theta), s, sin(theta))), 0)
                self.assertAlmostEqual(1-v[0], cos(theta)**2)
                self.assertAlmostEqual(-v[2], cos(theta)*sin(theta))

    def test_faceted_delay(self):
        d, h = 4-sqrt(2)*.5, .001/2
        x0, previous = d-h-1, 0
        for scale in (1, 10, 100, 1000):
            beta = .001/(32*scale)
            a, b = cos(beta), sin(beta)
            start = x0+1/a
            delay = (1+h-1/a)/(b*b+a*b)
            self.assertGreater(delay, previous*9)
            previous = delay
            x, z = start+b*b*delay, -a*b*delay
            self.assertAlmostEqual(x-z, d)
            self.assertAlmostEqual((x-x0)*a+z*b, 1)
            self.assertTrue(start < x < d and -h <= z < 0)
            normals = [(a/sqrt(2), s/sqrt(2), b/sqrt(2)) for s in (-1, 1)]
            self.assertLess(dist(projected((1, 0, 0), normals), (b*b, 0, -a*b)), 1e-12)
            normals.append((1/sqrt(2), 0, -1/sqrt(2)))
            self.assertLess(hypot(*projected((1, 0, 0), normals)), 1e-12)


if __name__ == "__main__":
    unittest.main()
