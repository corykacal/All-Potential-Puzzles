"""Numerical checks for research/travel/arc_number.md. Standard library.

Coordinates: zeta in H stands for the line of (1, zeta), zeta = 0 is the point p.
"""

from math import cos, pi, sin, sqrt

from lab.polar_average import bar, dot, mul


def inverse(q):
    n = dot(q, q)
    return [x/n for x in bar(q)]


def sphere(zeta):
    """Point of the unit four-sphere with coordinate zeta."""
    n = dot(zeta, zeta)
    return [(1 - n)/(1 + n)] + [2*x/(1 + n) for x in zeta]


def seen_from(mu, zeta, rate):
    """Coordinate centred at mu and its velocity, for a point zeta moving at `rate`."""
    low = mul(bar(mu), zeta)
    low[0] += 1
    low = inverse(low)
    top = [a - b for a, b in zip(zeta, mu)]
    z = mul(top, low)
    drift = mul(mul(z, bar(mu)), rate)
    return z, mul([a - b for a, b in zip(rate, drift)], low)


def hidden(mu, zeta, rate):
    """Hidden velocity a of the polar frame that is singular at mu, as an imaginary quaternion."""
    z, v = seen_from(mu, zeta, rate)
    n = dot(z, z)
    w = mul(z, bar(v))
    return [0.0] + [2*x/(n*(1 + n)) for x in w[1:]]


def roll(mu, zeta, rate):
    """Signed spin of the polar frame of a globe with axis through mu. Coordinates are complex
    numbers, stored in the first two places."""
    z, v = seen_from(mu, zeta, rate)
    n = dot(z, z)
    return -(1 - n)/(1 + n)*mul(z, bar(v))[1]/n


def speed(zeta, rate):
    """Visible speed of the point."""
    return 2*sqrt(dot(rate, rate))/(1 + dot(zeta, zeta))


def route(t):
    """A closed smooth route through p = 0 with velocity along the first axis, and its rate."""
    zeta = [.8*sin(t), .5*(1 - cos(t)), .3*(1 - cos(2*t)), .2*(sin(2*t) - 2*sin(t))]
    rate = [.8*cos(t), .5*sin(t), .6*sin(2*t), .4*(cos(2*t) - cos(t))]
    return zeta, rate


def travel(mu, steps=20000):
    """Total travel of the polar frame singular at mu, and the visible length. The samples
    crowd near p."""
    h = 2/steps
    total = length = 0.0
    for i in range(steps):
        r = -1 + (i + .5)*h
        zeta, rate = route(pi*r**3)
        v = speed(zeta, rate)
        a = hidden(mu, zeta, rate)
        total += sqrt(v*v + dot(a, a))*3*pi*r*r*h
        length += v*3*pi*r*r*h
    return total, length


def flux(mu, lo, hi, steps=4000):
    """Flux through the sections of the route near p, averaged over the sections whose first
    coordinate lies between lo and hi."""
    out = [0.0]*4
    h = .8/steps
    for i in range(steps):
        zeta, rate = route(-.4 + (i + .5)*h)
        if lo < zeta[0] < hi:
            a = hidden(mu, zeta, rate)
            n = sqrt(speed(zeta, rate)**2 + dot(a, a))
            out = [x + y/n*rate[0]*h/(hi - lo) for x, y in zip(out, a)]
    return out
