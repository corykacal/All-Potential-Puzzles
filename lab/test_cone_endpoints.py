"""One-turn shell formulas and the two-end shell lift, independent of PL claims."""
from cmath import exp
from math import cos, sin, sqrt
from unittest import TestCase, main

C = 1/4


def read(r, x, y):
    radius = sqrt(abs(x)**2+abs(y)**2)
    v = 2*x*y.conjugate()/radius if radius else 0j
    w = complex((abs(x)**2-abs(y)**2)/radius, v.imag) if radius else 0j
    z = complex(r, v.real)
    q = x/sqrt(radius) if radius else 0j
    return z, w, q.real/max(abs(q), C)


def make_point(u, t, phase):
    w = exp(1j*t)/sqrt(1+u*u)
    z = u*w
    r = z.real
    radius = sqrt(1-r*r)
    a = (radius+w.real)/2
    x = sqrt(radius*a)*exp(1j*phase)
    y = radius*complex(z.imag, -w.imag)/(2*x.conjugate())
    return r, x, y


def over_height(h, v, w, angle):
    q = complex(h*max(C, abs(v)), v*sqrt(1-h*h))
    r = w*sqrt(max(0, 1-abs(q)**4))
    radius = sqrt(1-r*r)
    return (r, sqrt(radius)*q,
            exp(1j*angle)*sqrt(max(0, radius*(radius-abs(q)**2))))


class EndpointChecks(TestCase):
    def test_one_turn(self):
        for j in range(-4, 5):
            u = j/32
            for k in range(-14, 15):
                t = k/5
                a = (sqrt(1+u*u*sin(t)**2)+cos(t))/(2*sqrt(1+u*u))
                for phase in (0, .25, 1.25, 3):
                    r, x, y = make_point(u, t, phase)
                    z, w, h = read(r, x, y)
                    self.assertAlmostEqual(r*r+abs(x)**2+abs(y)**2, 1)
                    self.assertAlmostEqual(z/w, u)
                    self.assertAlmostEqual(h, cos(phase)*min(1, sqrt(a)/C))
                    self.assertAlmostEqual(abs(x)**2/sqrt(1-r*r), a)

    def test_all_heights(self):
        for i in range(-8, 9):
            h = i/8
            for j in range(-16, 17):
                for k in range(-4, 5):
                    r, x, y = over_height(h, j/16, k/4, j*.1)
                    self.assertAlmostEqual(r*r+abs(x)**2+abs(y)**2, 1)
                    self.assertAlmostEqual(read(r, x, y)[2], h)

    def test_branch_arc(self):
        from math import acos
        for j in range(-8, 9):
            u = j/64
            g = 7/8+8*u*u
            for sign in (-1, 1):
                z, w, h = read(*make_point(u, .5, sign*acos(g)))
                self.assertAlmostEqual(z/w, u)
                self.assertAlmostEqual(h, g)
        # Square phases would give two sheets at the reference meridian.
        self.assertAlmostEqual(read(*make_point(0, 0, acos(7/8)))[2], 7/8)
        self.assertAlmostEqual(read(*make_point(0, 0, acos(-7/8)))[2], -7/8)


if __name__ == "__main__":
    main()
