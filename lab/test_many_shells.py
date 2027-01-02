"""Local checks for research/departure/many_shells.md. No topology inferred from samples."""
from cmath import exp, phase
from fractions import Fraction as Fr
from math import acos, cos, pi, sin, sqrt
from unittest import TestCase, main


def read(r, x1, x2):
    radius = sqrt(abs(x1)**2 + abs(x2)**2)
    if not radius:
        return complex(r), 0j, 0
    b = (abs(x1)**2 - abs(x2)**2) / radius
    a = 2*x1*x2.conjugate() / radius
    q = x1/sqrt(radius)
    return complex(r, a.real), complex(b, a.imag), q.real / max(.25, abs(q))


def pose(u, v, t, phi):
    w = exp(1j*t)/sqrt(1+u*u+v*v)
    z = complex(u, v)*w
    radius = sqrt(1-z.real**2)
    x1 = sqrt(radius*(radius+w.real)/2)*exp(1j*phi)
    x2 = radius*complex(z.imag, -w.imag)/(2*x1.conjugate())
    return z.real, x1, x2


def g(u):
    return .875+8*u*u


class ManyShells(TestCase):
    def test_critical_curvature_exact(self):
        # Take z=r, w=±R, giving critical phases at every selected latitude.
        # Also sample a two-parameter family and check the unconditioned identity.
        critical = small = 0
        for j in range(1, 22):
            a = Fr(j, 21)
            r, radius = (1-a*a)/(1+a*a), 2*a/(1+a*a)
            for k in range(-20, 21):
                b = Fr(k, 20)
                u = radius*2*b/(1+b*b)
                for sign in (-1, 1):
                    real_w = sign*radius*(1-b*b)/(1+b*b)
                    # z=r+iu and w real. Differentiate R²=u²+|w|² in t.
                    first = u*r/radius
                    second = (r*r-u*u-first*first)/radius
                    self.assertEqual(second+radius, real_w**2/radius**3)
                    if first:
                        continue
                    critical += 1
                    amplitude = (radius+real_w)/2
                    self.assertEqual(second-real_w,
                                     (1+4*amplitude**2)/radius-6*amplitude)
                    if 0 < amplitude <= Fr(1, 8):
                        small += 1
                        self.assertGreaterEqual(second-real_w, Fr(1, 4))
        self.assertGreater(critical, small)
        self.assertGreater(small, 0)

    def test_inverse_image_boundary_including_endpoint_intervals(self):
        for i in range(-8, 9):
            u = i/64
            for j in range(-8, 9):
                y = (j/8)*sqrt((1-g(u))/2)
                phi = 2*acos(sqrt(1-y*y))*(1 if y >= 0 else -1)
                m = 1/sqrt(1+u*u)
                xmax = sqrt(1-g(u)**2/(16*m*(1-2*y*y)**2))
                for k in (-8, -5, 0, 3, 8):
                    # Invert the x coordinate via monotone bisection in t.
                    lo, hi = 0, pi
                    for _ in range(55):
                        t = (lo+hi)/2
                        value = (sqrt(1+u*u*sin(t)**2)+cos(t))/2
                        if value > 1-(xmax*k/8)**2:
                            lo = t
                        else:
                            hi = t
                    r, x1, x2 = pose(u, 0, t if k >= 0 else -t, phi)
                    self.assertAlmostEqual(1, r*r+abs(x1)**2+abs(x2)**2)
                    z, w, h = read(r, x1, x2)
                    self.assertAlmostEqual(z/w, u)
                    if max(abs(i),abs(j),abs(k)) == 8:
                        self.assertAlmostEqual(h, g(u))
                    else:
                        self.assertGreater(h, g(u))

    def test_normal_meridian_cycles(self):
        normal = []
        for i in range(129):
            a = 2*pi*i/128
            z, w, h = read(*pose(0, .01*cos(a), 0, acos(g(0))+.01*sin(a)))
            normal.append(complex((z/w).imag, h-g((z/w).real)))
        increments = [phase(q/p) for p, q in zip(normal, normal[1:])]
        self.assertLess(max(map(abs, increments)), pi/4)
        self.assertAlmostEqual(sum(increments), -2*pi)
        for n in (2, 3, 7, 999):
            shift = exp(1j*sum(increments)/n)
            self.assertAlmostEqual(shift, exp(-2j*pi/n))


if __name__ == "__main__":
    main()
