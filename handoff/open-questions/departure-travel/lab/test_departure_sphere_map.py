"""Checks for research/universal/departure_dimension.md. Run: python -B lab/test_departure_sphere_map.py (about 2 s)."""
import cmath
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import departure_sphere_map as m


def unit(rng, n):
    v = [rng.gauss(0, 1) for _ in range(n)]
    r = math.sqrt(sum(x * x for x in v))
    return [x / r for x in v]


def s3(rng):
    v = unit(rng, 4)
    return complex(v[0], v[1]), complex(v[2], v[3])


def check_sphere(rng):
    for k in range(3000):
        r = 1.0 if k % 5 == 0 else rng.random()
        p = m.sphere_point([r * x for x in unit(rng, 3)], unit(rng, 3))
        assert abs(abs(p[0]) ** 2 + abs(p[1]) ** 2 - 1) < 1e-12
        assert abs(abs(p[2]) ** 2 + abs(p[3]) ** 2 - 1) < 1e-12
        assert abs(m.value(m.coefficients(*p), 0, 0)) < 1e-12
    b = unit(rng, 3)
    p, q = m.sphere_point(b, unit(rng, 3)), m.sphere_point(b, unit(rng, 3))
    assert max(abs(x - y) for x, y in zip(p, q)) < 1e-7


def check_saddles(rng):
    """Newton search for critical points of F on random fibers. Any with value near
    zero must have negative Hessian determinant, and every fiber must take both signs."""
    crit = 0
    for _ in range(400):
        c = m.coefficients(*s3(rng), *s3(rng))
        grid = [m.value(c, .1 * i, .1 * j) for i in range(0, 63, 3) for j in range(0, 63, 3)]
        assert min(grid) < 0 < max(grid)
        for _ in range(6):
            s, t = rng.uniform(0, 6.3), rng.uniform(0, 6.3)
            for _ in range(40):
                x, y, z = (u.real for u in m.terms(c, s, t))
                det = (x + z) * (y + z) - z * z
                if abs(det) < 1e-9:
                    break
                g, h = m.gradient(c, s, t)
                # second derivatives are -(x+z), -z, -(y+z)
                s += ((y + z) * g - z * h) / det
                t += ((x + z) * h - z * g) / det
            if math.hypot(*m.gradient(c, s, t)) < 1e-10:
                x, y, z = (u.real for u in m.terms(c, s, t))
                f = x + y + z
                q = (x * x + y * y + z * z)
                assert abs(m.hessian_det(c, s, t) - (f * f - q) / 2) < 1e-10
                crit += 1
                if abs(f) < 1e-3:
                    assert m.hessian_det(c, s, t) < 0
    assert crit > 500
    return crit


def check_monkey_escape(rng):
    """Start at the most singular pose and follow rapidly turning requests."""
    worst_gap = 0.0
    for trial in range(40):
        z1, z2, w1, w2 = m.monkey_pose(rng.uniform(0, 6))
        c0 = m.coefficients(z1, z2, w1, w2)
        assert abs(m.value(c0, 0, 0)) < 1e-12
        assert math.hypot(*m.gradient(c0, 0, 0)) < 1e-12
        f = [rng.uniform(-1, 1) for _ in range(4)]
        angle = rng.choice([0, math.pi / 2, math.pi, -math.pi / 2, 3 * math.pi / 4, -math.pi / 4])
        prev_r = 0.0
        for k in range(400, 0, -1):
            tau = 1e-3 * 0.97 ** k
            # a lift of the request to S^3 x S^3, oscillating without limit at time zero
            osc = math.sin(1 / tau ** .5) * tau
            a = complex(f[0] * tau, f[1] * osc)
            b = complex(f[2] * osc, f[3] * tau)
            z = (z1 + a * z2, z2 - a.conjugate() * z1)
            w = (w1 + b * w2, w2 - b.conjugate() * w1)
            n, l = (math.hypot(abs(u[0]), abs(u[1])) for u in (z, w))
            c = m.coefficients(z[0] / n, z[1] / n, w[0] / l, w[1] / l)
            # the constraint changes by at most 8 tau, its size on the circle is of order r^3
            r = 6 * tau ** (1 / 3)
            p = m.zero_on_circle(c, 0, 0, r, angle)
            assert p is not None
            assert abs(m.value(c, *p)) < 1e-12 and r >= prev_r
            prev_r = r
            worst_gap = max(worst_gap, abs(m.value(c, *p)))
    return worst_gap


def check_one_negative_region(rng, n=48):
    """{F < 0} on the torus is connected for random and for nearly singular fibers."""
    for trial in range(150):
        if trial % 3:
            c = m.coefficients(*s3(rng), *s3(rng))
        else:
            z1, z2, w1, w2 = m.monkey_pose(rng.uniform(0, 6))
            c = tuple(u * (1 + .2 * rng.random()) for u in m.coefficients(z1, z2, w1, w2))
        h = 2 * math.pi / n
        for sign in (1, -1):
            left = {(i, j) for i in range(n) for j in range(n) if sign * m.value(c, i * h, j * h) < 0}
            stack = [min(left, key=lambda q: sign * m.value(c, q[0] * h, q[1] * h))]
            left.discard(stack[0])
            while stack:
                i, j = stack.pop()
                for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1), (1, -1), (-1, 1)):
                    q = ((i + a) % n, (j + b) % n)
                    if q in left:
                        left.discard(q)
                        stack.append(q)
            # a grid may cut off a tiny tip near a saddle, never a region with a deep value
            assert all(sign * m.value(c, i * h, j * h) > -.02 for i, j in left)


if __name__ == "__main__":
    rng = random.Random(5)
    check_sphere(rng)
    n = check_saddles(rng)
    check_one_negative_region(rng)
    gap = check_monkey_escape(rng)
    # dimensions of the source in the general construction
    for d in range(3, 12):
        D, fiber = d + 2, 4
        for i in range(d - 3, -1, -1):
            assert fiber == D - i - 1
            k = 4 * fiber + 1
            D, fiber = D + k, 5 * fiber + 2
        assert D == fiber == (9 * 5 ** (d - 2) - 1) // 2
    print("sphere chart, %d critical points, one negative region per fiber, escapes from the monkey saddle, dimension count: ok" % n)
