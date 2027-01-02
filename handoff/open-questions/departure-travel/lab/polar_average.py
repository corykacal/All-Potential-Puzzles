"""Numerical checks for research/travel/polar_average.md. Standard library, about two seconds.

Vectors of H^2 are lists of eight reals (two quaternions). Scalars act on the right.
"""

from math import acos, cos, gamma, pi, sin, sqrt
import random


def mul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return [a*e - b*f - c*g - d*h, a*f + b*e + c*h - d*g,
            a*g - b*h + c*e + d*f, a*h + b*g - c*f + d*e]


def bar(q):
    return [q[0], -q[1], -q[2], -q[3]]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def unit(a):
    n = sqrt(dot(a, a))
    return [x/n for x in a]


def angle(a, b):
    return acos(max(-1.0, min(1.0, dot(a, b)/sqrt(dot(a, a)*dot(b, b)))))


def pair(v, w):
    """The quaternionic product v* w."""
    return [x + y for x, y in zip(mul(bar(v[:4]), w[:4]), mul(bar(v[4:]), w[4:]))]


def scale(v, q):
    return mul(v[:4], q) + mul(v[4:], q)


def point(w):
    """The point of the unit four-sphere under the line of a unit vector w."""
    a, b = w[:4], w[4:]
    return [dot(a, a) - dot(b, b)] + [2*x for x in mul(b, bar(a))]


def over(x):
    """Some unit vector in the line over x."""
    if x[0] > -0.5:
        a = sqrt((1 + x[0])/2)
        return [a, 0, 0, 0] + [y/(2*a) for y in x[1:]]
    b = sqrt((1 - x[0])/2)
    return [y/(2*b) for y in bar(x[1:])] + [b, 0, 0, 0]


def polar(x, pole):
    """Frame vector at x transported along the meridian from a unit vector at the pole."""
    p = over(x)
    return unit(scale(p, pair(p, pole)))


def normal(rng, n):
    return unit([rng.gauss(0, 1) for _ in range(n)])


def circle(x, y, z):
    """Centre, two orthonormal axes and radius of the circle through three points."""
    e = unit([b - a for a, b in zip(x, y)])
    w = [b - a for a, b in zip(x, z)]
    f = unit([b - dot(w, e)*a for a, b in zip(e, w)])
    d = sqrt(dot([b - a for a, b in zip(x, y)], [b - a for a, b in zip(x, y)]))
    p, q = dot(w, e), dot(w, f)
    k = (p*p + q*q - d*p)/(2*q)
    centre = [a + d/2*b + k*c for a, b, c in zip(x, e, f)]
    return centre, e, f, sqrt(d*d/4 + k*k)


def weight(r):
    """Density in R^3 of the offset of the circle through a point, a direction and a random point."""
    return 15/(8*pi)*(1 + r*r)**-3.5


def radial(f, steps=4000):
    """Integral over R^3 of f(|eta|) weight, by the midpoint rule in an angle."""
    h = pi/2/steps
    total = 0.0
    for i in range(steps):
        t = (i + 0.5)*h
        r = sin(t)/cos(t)
        total += f(r)*weight(r)*4*pi*r*r/cos(t)**2*h
    return total


def mean_distance(a, r):
    """Mean of |a + eta| over the sphere |eta| = r in R^3."""
    lo, hi = min(a, r), max(a, r)
    return hi + lo*lo/(3*hi) if hi else 0.0


def beta_value():
    return 2*gamma(3.5)*gamma(.5)/gamma(4)/(gamma(2)*gamma(.5)/gamma(2.5))


def two_point(p, q, rng, n):
    """Mean over random z of the angle between p and q after the projection that kills the line of z."""
    total = 0.0
    for _ in range(n):
        v = normal(rng, 8)
        total += angle(pair(v, p), pair(v, q))
    return total/n


def loop(labels):
    """Sum of steps of a list of unit quaternions closed by the opposite of the first."""
    ends = labels[1:] + [[-t for t in labels[0]]]
    return sum(angle(a, b) for a, b in zip(labels, ends))
