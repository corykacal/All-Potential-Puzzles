"""The five-sphere Re(z1 + w1 - z1 w1 + z2 w2) = 0 in S^3 x S^3, read by two Hopf maps.

Used by research/universal/departure_dimension.md. Standard library only.
A pose is four complex numbers (z1, z2, w1, w2). Turning z by e^{is} and w by
e^{it} keeps the reading and sends the constraint to
F(s,t) = Re(A e^{is} + B e^{it} + D e^{i(s+t)}).
"""
import cmath
import math


def coefficients(z1, z2, w1, w2):
    return z1, w1, z2 * w2 - z1 * w1


def value(c, s, t):
    a, b, d = c
    return (a * cmath.exp(1j * s) + b * cmath.exp(1j * t)
            + d * cmath.exp(1j * (s + t))).real


def terms(c, s, t):
    a, b, d = c
    return (a * cmath.exp(1j * s), b * cmath.exp(1j * t),
            d * cmath.exp(1j * (s + t)))


def gradient(c, s, t):
    x, y, z = terms(c, s, t)
    return -(x.imag + z.imag), -(y.imag + z.imag)


def hessian_det(c, s, t):
    x, y, z = (u.real for u in terms(c, s, t))
    return (x + z) * (y + z) - z * z


def sphere_point(b, zeta):
    """Point of the constraint set from b in the closed unit ball of R^3 and a unit
    vector zeta of R^3. All zeta give the same point when |b| = 1."""
    top = math.sqrt(3) - 1
    r = math.sqrt(sum(x * x for x in b))
    # z runs over the part Re z1 <= top of S^3, with Re z1 = -1 at b = 0
    x0 = -1 + r * r * (top + 1)
    k = math.sqrt((1 - x0) * (top + 1))      # (1-x0)(1+x0) = r^2 k^2
    z = [x0] + [k * x for x in b]
    v = [1 - z[0], z[1], z[2], -z[3]]
    n2 = 2 - 2 * x0
    n = math.sqrt(n2)
    e = [x / n for x in v]
    # rotation in the plane of (1,0,0,0) and e that takes the first to the second
    y = [0.0] + list(zeta)
    p = sum(y[i] * e[i] for i in range(4)) / (1 + e[0])
    y = [y[i] - p * (e[i] + (1 if i == 0 else 0)) for i in range(4)]
    h = math.sqrt(max(0.0, 1 - x0 * x0 / n2))
    w = [-x0 * v[i] / n2 + h * y[i] for i in range(4)]
    return complex(z[0], z[1]), complex(z[2], z[3]), complex(w[0], w[1]), complex(w[2], w[3])


def monkey_pose(phase=0.0):
    """A pose at which value, gradient and second derivatives all vanish."""
    a = 1 / math.sqrt(3)
    z2 = math.sqrt(1 - a * a) * cmath.exp(1j * phase)
    return 1j * a, z2, 1j * a, complex(-a * a, -a) / z2


def zero_on_circle(c, s0, t0, r, angle, width=0.35):
    """The crossing of F = 0 with a small circle near the given angle, by bisection."""
    def f(u):
        return value(c, s0 + r * math.cos(u), t0 + r * math.sin(u))
    lo, hi = angle - width, angle + width
    flo, fhi = f(lo), f(hi)
    if flo * fhi >= 0:
        return None
    for _ in range(80):
        mid = (lo + hi) / 2
        if f(mid) * flo > 0:
            lo = mid
        else:
            hi = mid
    u = (lo + hi) / 2
    return s0 + r * math.cos(u), t0 + r * math.sin(u)
