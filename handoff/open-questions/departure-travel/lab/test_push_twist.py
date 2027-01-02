"""Second check of Step 4 of research/departure/four_sphere_bypass.md.

The four-sphere is standard, but the identification h of S^4 x D^2 with itself
is far from the identity over a cap around one point of the 2-skeleton. So the
bundle off the tip, the section and the joins are tested with a real h. The tip
references include poses on the boundary of the device. Own code, nothing is
taken from tip_push.py. Needs numpy, about 7 seconds.
"""
from unittest import TestCase, main
import numpy as np

BOX = .2                 # radius b of the control ball
CAP = .22                # angular radius of the support W of h
RATE = 12.               # mu(rho) = RATE (rho + rho/|w|)
rng = np.random.default_rng(7)
Q = np.linalg.qr(np.c_[np.ones(6), rng.normal(size=(6, 5))])[0][:, 1:]
norm = np.linalg.norm


def rounded(x):
    v = Q.T @ (x - 1 / 6)
    return v / norm(v)


def surface(y):
    y = y - y.min()
    return y / y.sum()


def parts(x):
    """Level s and the two unnormalized ends of x on the simplex boundary."""
    order = np.argsort(-x, kind="stable")
    lam = np.append(x[order], 0.)
    low, high = np.zeros(6), np.zeros(6)
    for k in range(1, 6):
        (low if k <= 3 else high)[order[:k]] += lam[k - 1] - lam[k]
    return high.sum(), low, high


def level(v, f):
    s, low, high = parts(surface(Q @ v))
    if s < 1e-15 or s > 1 - 1e-15:
        return v
    t = f(s)
    return rounded(low * (1 - t) / (1 - s) + high * t / s)


def push(r, v):
    c = 1 / (2 * r)
    return level(v, lambda s: s / r if s <= .5 else c + (2 * s - 1) * (1 - c))


def unpush(r, v):
    c = 1 / (2 * r)
    return level(v, lambda t: t * r if t <= c else .5 + .5 * (t - c) / (1 - c))


# h is supported over a cap about the centre of a triangle of the simplex.
POLE = rounded(np.array([1, 1, 1, 0, 0, 0]) / 3)
F = np.linalg.qr(np.c_[POLE, rng.normal(size=(5, 4))])[0]
F[:, 0] = POLE
G1, G2 = np.array([3., -2.]), np.array([-1., 4.])


def bump(u):
    return max(0., 1 - np.arccos(np.clip(u @ POLE, -1, 1)) / CAP)


def turn(u, angle):
    z, c, s = F.T @ u, np.cos(angle), np.sin(angle)
    return F @ np.array([z[0], c * z[1] - s * z[2], s * z[1] + c * z[2],
                         c * z[3] + s * z[4], c * z[4] - s * z[3]])


def unit(w):
    return w / max(1., norm(w))


def shift(u):
    a = 5 * (F.T @ u)[1]
    return .85 * bump(u) * np.array([np.cos(a), np.sin(a)])


def slide(a, w):
    r = norm(w)
    return w if r >= 1 else w + (1 - r) * a


def unslide(a, w):
    if norm(w) >= 1:
        return w
    lo, hi = 0., 1.
    for _ in range(60):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if norm(w - (1 - m) * a) > m else (lo, m)
    return w - (1 - hi) * a


def h(u, w):
    u = turn(u, bump(u) * (1 + unit(w) @ G1))
    w = slide(shift(u), w)
    return turn(u, bump(u) * (unit(w) @ G2)), w


def unh(u, w):
    u = turn(u, -bump(u) * (unit(w) @ G2))
    w = unslide(shift(u), w)
    return turn(u, -bump(u) * (1 + unit(w) @ G1)), w


def steer(c, x):
    return (x + c) / norm(x + c)


def unsteer(c, y):
    k = y @ c
    return y * (k + np.sqrt(k * k + 1 - c @ c)) - c


def kappa(c, x, y):
    return norm(x + c) * y - x


def bundle(v, w, c):
    r = norm(v)
    x, y = h(v / r, w / r)
    return r, steer(c, push(max(1., norm(w / r)), x)), r * y, c


def unbundle(r, y, z, c):
    u, w = unh(unpush(max(1., norm(z / r)), unsteer(c, y)), z / r)
    return r * u, r * w, c


def sphere(k):
    z = rng.normal(size=k)
    return z / norm(z)


def ball(k):
    return sphere(k) * rng.random() ** (1 / k)


def cap_point():
    a = CAP * rng.random()
    return F @ np.r_[np.cos(a), np.sin(a) * sphere(4)]


def tour(nodes, t):
    """Node j at time 2^-j, so infinitely fast as t tends to 0."""
    j = int(np.floor(-np.log2(t)))
    a = t * 2. ** (j + 1) - 1
    return rounded(surface((1 - a) * nodes[j + 1] + a * nodes[j]))


class PushTwist(TestCase):
    def test_support_misses_the_ball(self):
        for _ in range(3000):
            self.assertLess(parts(surface(Q @ cap_point()))[0], .5)

    def test_bundle_and_section(self):
        moved = 0
        for _ in range(3000):
            u = cap_point() if rng.random() < .6 else sphere(5)
            w = ball(2) * rng.choice([1, 1, 3, 50])
            x, y = h(u, w)
            moved = max(moved, norm(y - w), norm(x - u))
            np.testing.assert_allclose(np.r_[unh(x, y)], np.r_[u, w], atol=1e-10)
            self.assertAlmostEqual(max(1, norm(w)), max(1, norm(y)))
            r, c, w = .001 + .998 * rng.random() ** 3, BOX * ball(5), ball(2)
            q = bundle(r * u, w, c)
            self.assertLessEqual(norm(q[2]), 1 + 1e-12)
            np.testing.assert_allclose(np.r_[unbundle(*q)], np.r_[r * u, w, c], atol=1e-10)
            a, d = unh(u, np.zeros(2))
            self.assertLess(norm(d), 1)
            q = bundle(r * a, r * d, np.zeros(5))
            np.testing.assert_allclose(np.r_[q[0], q[1]], np.r_[r, u], atol=1e-10)
        self.assertGreater(moved, .5)

    def test_lift_at_boundary_references(self):
        for trial in range(6):
            w0 = [np.zeros(2), sphere(2), .3 * sphere(2)][trial % 3]
            c0, e = BOX * sphere(5) * (1 if trial % 2 else .5), sphere(2)
            nodes = []
            for _ in range(48):
                k = int(rng.integers(1, 5))
                x = np.zeros(6)
                x[rng.permutation(6)[:k]] = rng.dirichlet(np.ones(k))
                nodes.append(x)
            near = [x + 2. ** -j * .05 * rng.normal(size=6) for j, x in enumerate(nodes)]
            for t in np.exp(np.linspace(np.log(2. ** -44), np.log(.005), 800)):
                w = w0 if trial % 3 else np.sqrt(t) * e
                r = norm(w) / t
                mu = min(1., RATE * (t + 1 / r))
                c = (1 - mu) * c0
                u = level(unsteer(c, tour(near, t)), lambda s: (1 + s) / 2)
                want = tour(nodes, t)
                c = kappa(c, push(r, h(u, w / t)[0]), want)
                self.assertLessEqual(norm(c), BOX + 1e-12)
                self.assertLessEqual(norm(c - c0), 2 * BOX * mu + 1e-12)
                q = bundle(t * u, w, c)
                self.assertLess(abs(q[0] / t - 1) + norm(q[1] - want), 1e-12)

    def test_joins(self):
        for _ in range(150):
            ends = [((.05 + .9 * rng.random()) * sphere(5), ball(2), BOX * ball(5))
                    for _ in range(2)]
            a, b = bundle(*ends[0]), bundle(*ends[1])
            for k in (0, .25, .5, .75, 1):
                y = (1 - k) * a[1] + k * b[1] + k * (1 - k) * sphere(5)
                q = ((1 - k) * a[0] + k * b[0], y / norm(y),
                     (1 - k) * a[2] + k * b[2], (1 - k) * a[3] + k * b[3])
                p = unbundle(*q)
                self.assertLessEqual(norm(p[1]), 1 + 1e-10)
                np.testing.assert_allclose(np.r_[bundle(*p)], np.r_[q], atol=1e-10)
                if k in (0, 1):
                    np.testing.assert_allclose(np.r_[p], np.r_[ends[int(k)]], atol=1e-9)


if __name__ == "__main__":
    main()
