"""Builds the moves of Proposition 8 of research/universal/departure_dimension.md for
N = the projective plane, M = the two-sphere, with the smaller set A of
research/universal/departure_dimension_review.md. Needs numpy. Run time in the note.

Points of M are unit vectors of R^3. Chart j of N divides by coordinate j, so one
parameter moves a point and its antipode at the same time.
"""
import math
import random

import numpy as np

H = 1.1          # the open cubes |x| < 1 of the three charts cover N


def chart(p, j):
    a, b = [i for i in range(3) if i != j]
    return None if abs(p[j]) < 1e-9 else np.array([p[a], p[b]]) / (p[j] * H)


def point(x, j, sign):
    a, b = [i for i in range(3) if i != j]
    p = np.zeros(3)
    p[j], p[a], p[b] = 1, H * x[0], H * x[1]
    return sign * p / np.linalg.norm(p)


def move(p, j, v):
    if not v.any():
        return p
    x = chart(p, j)
    if x is None or abs(x).max() >= 2:
        return p
    return point(x + (1 - abs(x).max() / 2) * v, j, 1 if p[j] > 0 else -1)


def unmove(p, j, v):
    if not v.any():
        return p
    y = chart(p, j)
    if y is None or abs(y).max() >= 2:
        return p
    lam = min(min((2 - y[i]) / (2 - v[i]), (2 + y[i]) / (2 + v[i])) for i in range(2))
    return point(y - lam * v, j, 1 if p[j] > 0 else -1)


def apply(c, p):
    for rnd in c:
        for j in range(3):
            p = move(p, j, rnd[j])
    return p


def undo(c, p):
    for rnd in c[::-1]:
        for j in (2, 1, 0):
            p = unmove(p, j, rnd[j])
    return p


def segment(a, b, t):
    p = (1 - t) * a + t * b
    return p / np.linalg.norm(p)


BIG = [0.0]


def follow(points):
    """Step (i): parameters, one round per step, that carry points[0] through the list."""
    out = np.zeros((len(points) - 1, 3, 2))
    for k in range(len(points) - 1):
        a, b = points[k], points[k + 1]
        if np.array_equal(a, b):
            continue
        bump = np.array([0 if chart(a, j) is None else max(0., 1 - abs(chart(a, j)).max())
                         for j in range(3)])
        mu = bump / bump.sum()
        cur, t = a, 0.0
        for j in range(3):
            if mu[j] == 0:
                continue
            t += mu[j]
            new = segment(a, b, min(t, 1.0))
            x, y = chart(cur, j), chart(new, j)
            assert cur[j] * new[j] > 0 and abs(x).max() <= 1.5 and abs(y).max() <= 1.5
            out[k, j] = (y - x) / (1 - abs(x).max() / 2)
            BIG[0] = max(BIG[0], abs(out[k, j]).max())
            cur = new
    return out


def arc(a, b, n):
    w = math.acos(max(-1, min(1, a @ b)))
    if w < 1e-12:
        return [a] * (n + 1)
    return [(math.sin((1 - i / n) * w) * a + math.sin(i / n * w) * b) / math.sin(w) for i in range(n + 1)]


class Steering:
    """The set A and the map alpha for one point m. A is made of the eight faces of an
    octahedron and one strip for each of its twelve edges."""

    def __init__(self, m, rng, n1=18, n2=18, n3=170):
        self.m, self.n1, self.n2, self.n3 = m, n1, n2, n3
        self.pole = {}
        for e in self.edges():
            # a point that no loop over this edge comes near
            pts = [self.loop(e, y, r) for y in self.edge_points(e, 9) for r in np.linspace(0, 1, 41)]
            pts = np.array(pts)
            best = None
            for _ in range(400):
                z = np.array([rng.gauss(0, 1) for _ in range(3)])
                z /= np.linalg.norm(z)
                gap = 1 - (pts @ z).max()
                if best is None or gap > best[0]:
                    best = (gap, z)
            self.pole[e] = best

    @staticmethod
    def edges():
        """(axis, sign, axis, sign) spans the edge. The two faces differ in the third sign."""
        return [(a, s, b, t) for a in range(3) for b in range(a + 1, 3) for s in (1, -1) for t in (1, -1)]

    @staticmethod
    def edge_points(e, n):
        a, s, b, t = e
        for i in range(n):
            p = np.zeros(3)
            p[a], p[b] = s * (1 - i / (n - 1)), t * i / (n - 1)
            yield p / np.linalg.norm(p)

    @staticmethod
    def faces(e):
        a, s, b, t = e
        f = [0, 0, 0]
        f[a], f[b] = s, t
        c = 3 - a - b
        g = list(f)
        f[c], g[c] = 1, -1
        return tuple(f), tuple(g)

    def sigma(self, face, y):
        """Carry m to the middle of the face and then to y."""
        mid = np.array(face) / math.sqrt(3)
        if self.m @ mid > -0.9:
            way = arc(self.m, mid, self.n1)
        else:
            h = np.cross(self.m, [0.3, -0.5, 0.8])
            h /= np.linalg.norm(h)
            way = arc(self.m, h, self.n1 // 2) + arc(h, mid, self.n1 - self.n1 // 2)[1:]
        return follow(way + [segment(mid, y, i / self.n2) for i in range(1, self.n2 + 1)])

    def loop(self, e, y, r):
        f, g = self.faces(e)
        return apply((1 - r) * self.sigma(f, y) + r * self.sigma(g, y), self.m)

    def strip(self, e, y, r):
        """gamma(y, r): the straight path of parameters, then rounds that bring the loop back to y."""
        f, g = self.faces(e)
        c = (1 - r) * self.sigma(f, y) + r * self.sigma(g, y)
        p = apply(c, self.m)
        z = self.pole[e][1]
        u = lambda q: (q - (q @ z) * z) / (1 - q @ z)
        a, b = u(p), u(y)
        way = [p]
        for i in range(1, self.n3 + 1):
            w = a + (b - a) * i / self.n3
            n = w @ w
            way.append((2 * w + (n - 1) * z) / (n + 1))
        if r in (0, 1):
            way = [y] * (self.n3 + 1)
        return np.concatenate([c, follow(way)])

    def on_face(self, face, y):
        return np.concatenate([self.sigma(face, y), np.zeros((self.n3, 3, 2))])


def face_of(p):
    return tuple(1 if x > 0 else -1 for x in p)


def unit(rng):
    v = np.array([rng.gauss(0, 1) for _ in range(3)])
    return v / np.linalg.norm(v)


def main(seed=3):
    rng = random.Random(seed)
    # the moves are bijections and agree with the antipode
    for _ in range(2000):
        p, j = unit(rng), rng.randrange(3)
        v = np.array([rng.uniform(-.5, .5), rng.uniform(-.5, .5)])
        q = move(p, j, v)
        assert np.abs(unmove(q, j, v) - p).max() < 1e-12
        assert np.abs(move(-p, j, v) + q).max() < 1e-12
    worst = close = jump = 0.0
    for trial in range(2):
        m = unit(rng)
        S = Steering(m, rng)
        assert min(g[0] for g in S.pole.values()) > 1e-3
        # onto: faces read the identity
        for _ in range(60):
            y = unit(rng)
            close = max(close, np.abs(apply(S.on_face(face_of(y), y), m) - y).max())
        # strips: constant reading y, and the right ends
        for e in S.edges():
            f, g = S.faces(e)
            for _ in range(6):
                t = rng.random()
                y = segment(*(list(S.edge_points(e, 2))), t)
                r = rng.random()
                c = S.strip(e, y, r)
                close = max(close, np.abs(apply(c, m) - y).max())
                # a small change of (y, r) changes the parameters by a comparable amount
                y2 = segment(*(list(S.edge_points(e, 2))), min(1, t + 1e-7))
                jump = max(jump, np.abs(S.strip(e, y2, min(1, r + 1e-7)) - c).max() / 1e-7)
                assert np.abs(S.strip(e, y, 0) - S.on_face(f, y)).max() < 1e-12
                assert np.abs(S.strip(e, y, 1) - S.on_face(g, y)).max() < 1e-12
                # near the end of the strip the parameters tend to those of the face
                assert np.abs(S.strip(e, y, 1e-9) - S.on_face(f, y)).max() < 1e-4
        # departure from a tip pose x: a tip pose in the same face as m, moved to m first
        fm = face_of(m)
        while True:
            x = unit(rng)
            if face_of(x) == fm:
                break
        first = follow([segment(x, m, i / 30) for i in range(31)])
        assert np.abs(apply(first, x) - m).max() < 1e-10
        ratio = 0.0
        for k in range(7):                       # radius between 2^-(k+1) and 2^-k
            a, b = unit(rng), unit(rng)
            b = b - (a @ b) * a
            b /= np.linalg.norm(b)
            circle = lambda s: math.cos(2 * math.pi * s) * a + math.sin(2 * math.pi * s) * b
            cuts = []                             # where the request crosses an edge
            for axis in range(3):
                s = math.atan2(-a[axis], b[axis]) / (2 * math.pi) % .5
                cuts += [(s, axis), (s + .5, axis)]
            for s in np.linspace(0, 1, 40):
                th = circle(s)
                c = np.concatenate([first, S.on_face(face_of(th), th)])
                rho = 2.0 ** -(k + 1) * (1 + s)
                pose = undo(c, th)
                assert np.abs(apply(c, pose) - th).max() < 1e-9
                ratio = max(ratio, np.abs(pose - x).max() / rho)
            for s, axis in cuts:
                y = circle(s)
                y[axis] = 0
                y /= np.linalg.norm(y)
                a1, b1 = [i for i in range(3) if i != axis]
                e = (a1, 1 if y[a1] > 0 else -1, b1, 1 if y[b1] > 0 else -1)
                before = circle(s - 1e-6)[axis] > 0
                half = 1e-6 * 2.0 ** -k           # the crossing of the strip takes this long
                for i in range(12):
                    r = i / 11
                    th = circle(s + half * (2 * r - 1))
                    c = np.concatenate([first, S.strip(e, y, 1 - r if not before else r)])
                    rho = 2.0 ** -(k + 1) * (1 + s % 1)
                    pose = undo(c, th)
                    assert np.abs(apply(c, pose) - th).max() < 1e-8
                    ratio = max(ratio, np.abs(pose - x).max() / rho)
        worst = max(worst, ratio)
    assert BIG[0] <= .5 and close < 1e-9 and worst <= 1
    print("steering on the projective plane: largest parameter %.3f, error of arrival %.1e, "
          "parameter change per unit %.0f, distance from the tip pose over radius at most %.2g: ok"
          % (BIG[0], close, jump, worst))


if __name__ == "__main__":
    main()
