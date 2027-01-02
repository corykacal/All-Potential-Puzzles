"""Rational certificates for research/travel/torn_programs.md. Standard library only, about one second."""
from fractions import Fraction as Q
from math import atan2, cos, gcd, isqrt, pi, sin, sqrt

D = 29                                   # v = (2,3,4); visible basis w = M(1,1,2), g = M(0,0,1)
C0 = (Q(13, 29), Q(4, 29))               # hidden coordinate of the two basis loops modulo one
RULES = ((0, 0), (0, 1), (-1, -1))       # Bezout vectors (-1,1,0), (1,1,-1), (0,-1,1)
WEIGHTS = (Q(581290, 10**6), Q(380586, 10**6), Q(8347, 10**6), Q(29777, 10**6))
OMEGA = (Q(135, 1000), Q(175, 1000))     # slope of the torn program inside its cell
TEARS = (((-1, 1), (Q(59, 100), Q(-5, 1000))),        # (translation, edge shared with that neighbor)
         ((-2, 1), (Q(41, 100), Q(5, 1000))),
         ((1, 0), (Q(-141, 100), Q(995, 1000))))


def dot(p, q): return sum(x * y for x, y in zip(p, q))
def inner(p, q): return Q(5 * p[0] * q[0] + 6 * (p[0] * q[1] + p[1] * q[0]) + 13 * p[1] * q[1], 29)
def dist_to_int(x): return abs(x - round(x))


def root(x, up, scale=10**12):
    """Rational bound for the square root, above or below."""
    n = x.numerator * scale * scale
    d = x.denominator
    r = isqrt(n // d)
    return Q(r + 1, scale) if up and r * r * d != n else Q(r, scale)


def rule_cost(k, u, up):
    a = (C0[0] + k[0], C0[1] + k[1])
    return root(inner(u, u) + D * dot(a, u) ** 2, up)


def torn_cost(u, up=True):
    tear = sum(dist_to_int(dot(C0, l) - dot(OMEGA, l)) * abs(e[0] * u[1] - e[1] * u[0]) for l, e in TEARS)
    return root(inner(u, u) + D * dot(OMEGA, u) ** 2, up) + root(Q(D), up) * tear


def mixture_below(bound, n=600):
    """Is the mean cost of the four programs at most bound times free length in EVERY direction?"""
    b = sqrt(5 / 29); c = 6 / 29 / b; e = sqrt(13 / 29 - c * c)     # Cholesky, only to choose directions
    dirs = []
    for i in range(n + 1):
        t = pi * i / n
        y = sin(t) / e
        dirs.append((Q(round(10**6 * (cos(t) - c * y) / b)), Q(round(10**6 * y))))
    dirs[-1] = (-dirs[0][0], -dirs[0][1])
    cost = [sum(p * rule_cost(k, u, True) for p, k in zip(WEIGHTS, RULES)) + WEIGHTS[3] * torn_cost(u) for u in dirs]
    for i in range(n):
        d, f = dirs[i], dirs[i + 1]
        m = (d[0] + f[0], d[1] + f[1])
        size = root(inner(m, m), True)
        if any(cost[j] * size > bound * inner(u, m) for j, u in ((i, d), (i + 1, f))): return False
    return True


def integer_rules_floor(weight=Q(77633, 100000), u=(Q(3766), Q(-10)), v=(Q(24), Q(-17))):
    """Lower bound for the value of every mixture of integer right inverses, from two test directions."""
    nu, nv = root(inner(u, u), True), root(inner(v, v), True)
    best = None
    for k in range(-12, 13):
        for l in range(-20, 21):
            c = weight * rule_cost((k, l), u, False) / nu + (1 - weight) * rule_cost((k, l), v, False) / nv
            best = c if best is None else min(best, c)
    return best


def loop_test(v, x):
    """Integer one-loop test. Returns (holds, squared price) or None when x is not admissible."""
    b = (v[1] * x[2] - v[2] * x[1], v[2] * x[0] - v[0] * x[2], v[0] * x[1] - v[1] * x[0])
    if gcd(*b) != 1: return None
    d, n, s = dot(v, v), dot(b, b), dot(x, v)
    if 2 * abs(s) > d: return None
    r = 6 * max(map(abs, v)) + 6
    for p in range(-r, r + 1):
        for q in range(-r, r + 1):
            rest = 1 - p * v[0] - q * v[1]
            if rest % v[2] == 0:
                a = (p, q, rest // v[2])
                if dot(a, x) == 0:
                    t = dot(a, b) % n
                    return d * t * (n - t) <= s * s, Q(d * dot(x, x), n)
    raise ValueError("no Bezout vector in the search box")


def tour_floor(m):
    """Lower bound of the explicit tour: share m of free length on the slanted line (37,-26)."""
    K, c = 841 / 5, 13 / 29
    f = sqrt(1 + K * c * c); s = K * c / f
    h2 = float(inner((Q(-37, 26), 1), (Q(-37, 26), 1)))
    g = sqrt(1 + D / 4 / h2); dg = (D / 2 / h2) / g
    eta = m / (1 - m) * dg / 2
    rho = max(-sqrt(1 - y * y / K) - y * c + f for y in (s + eta, s - eta))
    return (1 - m) * (f - rho) + m * g, f, g


if __name__ == "__main__":
    print("four programs below 5.9164:", mixture_below(Q(59164, 10000)))
    print("every mixture of integer rules at least", float(integer_rules_floor()))
    m = max((i / 10**5 for i in range(1, 1000)), key=lambda m: tour_floor(m)[0])
    print("explicit tour", m, tour_floor(m))
    print("(2,3,4):", loop_test((2, 3, 4), (1, 1, 2)))
