"""Check the shell decoder, local phase choices and singular examples."""
from cmath import exp
from math import acos, asin, cos, pi, sin, sqrt
from unittest import TestCase, main


def spherical(a, b, t):
    z, w = a*exp(1j*t), b*exp(1j*t)
    r = z.real
    v = z.imag
    radius = sqrt(v*v+abs(w)**2)
    if not radius:
        return r, 0j, 0j
    if v >= 0:
        x = sqrt(radius*(radius+v)/2)
        return r, x, radius*w.conjugate()/(2*x)
    y = sqrt(radius*(radius-v)/2)
    return r, radius*w/(2*y), y


def hopf(x, y):
    return abs(x)**2-abs(y)**2, 2*x*y.conjugate()


def read(r, x, y):
    radius = sqrt(abs(x)**2+abs(y)**2)
    if radius == 0:
        return hopf(r, 0j), 0, 0j
    v, w = hopf(x, y)
    q = (x*x+y*y)/radius
    return hopf(r+1j*v/radius, w/radius), q.real/max(.5, abs(q)), q


def adjust(x, y, q, h, sign):
    target = sign*acos(h*max(.5, abs(q))/abs(q))
    phase = (exp(1j*target)*abs(q)/q)**.5
    return x*phase, y*phase


class ShellLift(TestCase):
    def test_identities(self):
        for j in range(17):
            a = cos(j*pi/32)
            b = sin(j*pi/32)*exp(.27j*j)
            d = (b*b-a*a)/2
            for k in range(21):
                t = k*pi/20
                r, x, y = spherical(a, b, t)
                base, h, q = read(r, x, y)
                for got, want in zip(base, hopf(a, b)):
                    self.assertAlmostEqual(got, want)
                self.assertAlmostEqual(r*r+abs(x)**2+abs(y)**2, 1)
                self.assertAlmostEqual(abs(q)**2, .5+(d*exp(2j*t)).real)
                self.assertLessEqual(abs(h), 1)
                if abs(q) >= .5:
                    for target in (-1, -.4, 0, .4, 1):
                        u, v = adjust(x, y, q, target, 1)
                        self.assertAlmostEqual(read(r, u, v)[1], target)

    def test_two_zeros_and_pole(self):
        self.assertEqual(read(1, 0j, 0j)[1], 0)
        for k in range(3, 17):
            s = 4.**(-k)
            t = sqrt(s)
            # The normalized phase tends to i at this nonpolar zero.
            r, x, y = spherical(0, 1j, t)
            q = read(r, x, y)[2]
            self.assertAlmostEqual(q, (1-exp(-2j*t))/2)
            u, v = adjust(x, y, q, s, 1)
            self.assertAlmostEqual(read(r, u, v)[1], s)
            self.assertLess(abs(u-1/sqrt(2))+abs(v+1j/sqrt(2)), 4*t)
            # Rotating the initial phase turns the same zero into a regular one.
            r, x, y = spherical(0, 1j, asin(s)/2)
            mult = exp(-1j*pi/4)
            self.assertAlmostEqual(read(r, x*mult, y*mult)[1], s)
            # At a pole any direction converges.
            r, x, y = spherical(1, 0j, t)
            u, v = adjust(x, y, read(r, x, y)[2], s, -1)
            self.assertAlmostEqual(read(r, u, v)[1], s)
            self.assertLessEqual(abs(u)+abs(v), t)

    def test_cross_isotropic_base(self):
        for s in (-.07, -.01, .01, .07):
            a, b = cos(pi/4+s), sin(pi/4+s)
            # Dividing by the maximum over t would force t modulo pi
            # to jump from pi/2 to zero at full height.
            peaks = [abs(read(*spherical(a, b, t))[2]) for t in (0, pi/2)]
            self.assertEqual(peaks[0] > peaks[1], s > 0)
            # The actual decoder permits the same t all the way through.
            r, x, y = spherical(a, b, pi/4)
            q = read(r, x, y)[2]
            self.assertAlmostEqual(abs(q)**2, .5)
            u, v = adjust(x, y, q, 1, 1)
            self.assertAlmostEqual(read(r, u, v)[1], 1)


if __name__ == "__main__":
    main()
