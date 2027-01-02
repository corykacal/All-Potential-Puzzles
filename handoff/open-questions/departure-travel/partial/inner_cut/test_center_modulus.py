"""Checks of the whole glued deformation in research/universal/inner_cut.md.

Plays are piecewise linear with corners at any times. Every stage is evaluated
at arbitrary times from its formula. Bills are summed over a grid of times,
so they can only be too small and a reported excess would be a real failure.
Near plays that touch the top and then the bottom of their inner diamond the
program compares the motion with the two explicit bounds
coded in test_near_center.
Run with python -B partial/inner_cut/test_center_modulus.py (about twenty seconds, no output files).
"""
from bisect import bisect_right
import random
import unittest

SQUARE = [{0, 1}, {1, 2}, {2, 3}, {3, 0}]
HOLLOW = [{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}]
PATH = [{0, 1}, {1, 2}, {2, 3}]
LABELS = 4
GRID = 160
TINY = 1e-9
ZERO = (0.0,)*LABELS


def pos(x):
    return x if x > 0 else 0.0


def clip(x, a, b):
    return a if x < a else b if x > b else x


def mix(a, b, h):
    """Pose a moved by the fraction h towards b."""
    return tuple((1-h)*x+h*y for x, y in zip(a[0], b[0])), (1-h)*a[1]+h*b[1]


def far(a, b):
    return sum(abs(x-y) for x, y in zip(a[0], b[0]))+abs(a[1]-b[1])


def level(a):
    return sum(a[0])+abs(a[1])


class Play:
    """A piecewise linear play. The list holds (time, readings, y)."""

    def __init__(self, corners):
        full = [corners[0]]
        for b in corners[1:]:
            a = full[-1]
            if a[2]*b[2] < 0:
                h = a[2]/(a[2]-b[2])
                z, _ = mix(a[1:], b[1:], h)
                full.append((a[0]+h*(b[0]-a[0]), z, 0.0))
            full.append(b)
        self.c = full
        self.times = [t for t, _, _ in full]
        self.R = min(sum(z)+abs(y) for _, z, y in full)
        self.top, self.low = [], []
        m = -2.0
        for _, _, y in full:
            m = max(m, y)
            self.top.append(m)
        m = 2.0
        for _, _, y in reversed(full):
            m = min(m, y)
            self.low.append(m)
        self.low.reverse()
        back = m = 0.0
        for _, _, y in full:
            m = max(m, y)
            back = max(back, min(m, pos(-y)))
        self.k = pos(self.R-back)

    def spot(self, t):
        i = bisect_right(self.times, t)-1
        return max(0, min(i, len(self.c)-2))

    def at(self, t):
        i = self.spot(t)
        a, b = self.c[i], self.c[i+1]
        return mix(a[1:], b[1:], (t-a[0])/(b[0]-a[0]))

    def before(self, t):
        return max(self.top[self.spot(t)], self.at(t)[1])

    def after(self, t):
        return min(self.low[self.spot(t)+1], self.at(t)[1])

    def bill(self, P, d, c):
        s = 0.0
        for a, b in zip(self.c, self.c[1:]):
            s += d*sum(abs(x-y) for x, y in zip(a[1], b[1]))+P*abs(a[2]-b[2])
            s += c*abs(level(a[1:])-level(b[1:]))
        return s

    def steep(self):
        return max(abs(a[2]-b[2])/(b[0]-a[0]) for a, b in zip(self.c, self.c[1:]))

    def first_top(self):
        for a, b in zip(self.c, self.c[1:]):
            if b[2] >= self.R:
                return a[0]+(b[0]-a[0])*(self.R-a[2])/(b[2]-a[2])

    def last_low(self):
        for a, b in reversed(list(zip(self.c, self.c[1:]))):
            if a[2] <= -self.R:
                return a[0]+(b[0]-a[0])*(-self.R-a[2])/(b[2]-a[2])

    # pressed play
    def flat(self, t):
        z, y = self.at(t)
        x = sum(z)
        keep = pos(self.R-abs(y))
        return (tuple(keep*i/x for i in z) if x > 0 else ZERO), clip(y, -self.R, self.R)

    def enter(self, t):
        return pos(-self.before(t)-self.R)

    def leave(self, t):
        return pos(self.after(t)-self.R)


def straight(pose, t):
    """Constant-label path in the unit diamond with height 2t-1 through a label."""
    return tuple((1-abs(2*t-1))*x for x in pose), 2*t-1


class Motion:
    """The homotopy H of the note. Steps 0 to 9 each take a fraction."""

    STEPS = 10

    def __init__(self, g, kappa):
        self.g, R = g, g.R
        self.R = R
        self.T = T = min(R, g.k/kappa)
        self.s = R-T
        self.tau = self.label = None
        if T > 0:
            # the weight is positive exactly between these two clock readings
            lo, hi = g.last_low(), g.first_top()
            n, top, bottom = 60, 0.0, 0.0
            for i in range(n):
                u = lo+(hi-lo)*(i+.5)/n
                w = pos(R-pos(g.before(u)))*pos(R-pos(-g.after(u)))
                top += w*(u*(3-2*self.s)+self.s)/3
                bottom += w
            self.tau = top/bottom
            z, _ = self.unit(self.tau)
            self.label = tuple(i/sum(z) for i in z)

    def clock(self, t):
        return clip((3*t-self.s)/(3-2*self.s), 0.0, 1.0)

    def unit(self, t):
        z, y = self.g.flat(self.clock(t))
        return tuple(i/self.R for i in z), y/self.R

    def radial(self, t, h1, h2):
        """Approach and exit terms after the two changes in Stage C."""
        g, T, s, u = self.g, self.T, self.s, self.clock(t)
        a = g.enter(u)+pos(s-3*t)
        b = g.leave(u)+pos(s-3*(1-t))
        x, y = pos(1-T-2*t), pos(1-T-2*(1-t))
        a = (1-h1)*a+h1*min(a, x)
        b = (1-h1)*b+h1*min(b, y)
        return (1-h2)*a+h2*x, (1-h2)*b+h2*y

    def cut(self, v, t):
        """Unit path with both ends replaced by constant labels."""
        p, q = v*self.tau, 1-v*(1-self.tau)
        if p <= t <= q:
            return self.unit(t)
        if t < p:
            z, y = self.unit(p)
            new = -1+(y+1)*t/p
        else:
            z, y = self.unit(q)
            new = 1-(1-y)*(1-t)/(1-q)
        x = sum(z)
        return (tuple((1-abs(new))*i/x for i in z) if x > 0 else ZERO), new

    def inner(self, t):
        T = self.T
        return clip((t-(1-T)/2)/T, 0.0, 1.0)

    def at(self, step, h, t):
        g, R, T = self.g, self.R, self.T
        if step <= 1:
            # Stage A, then the waiting clock
            w = t if step == 0 else (1-h)*t+h*self.clock(t)
            z, y = g.flat(w)
            new = z, y-g.enter(w)+g.leave(w)
            return mix(g.at(t), new, h) if step == 0 else new
        if step == 2:
            # Stage B, the radius falls
            u, S = self.clock(t), R-h*self.s
            z, y = g.flat(u)
            f = S/R if R > 0 else 1.0
            a = g.enter(u)+h*pos(self.s-3*t)
            b = g.leave(u)+h*pos(self.s-3*(1-t))
            return tuple(f*i for i in z), f*y-a+b
        h1 = h if step == 3 else 1.0
        h2 = 0.0 if step < 7 else h if step == 7 else 1.0
        a, b = self.radial(t, h1, h2)
        if T <= 0:
            return ZERO, -a+b
        if step == 3:
            z, y = self.unit(t)
        elif step == 4:
            z, y = self.unit((1-h)*t+h*self.inner(t))
        elif step == 5:
            z, y = self.cut(h, self.inner(t))
        else:
            # constant label, first with the height left by the cut
            w = self.inner(t)
            y = mix(self.cut(1.0, w), (ZERO, 2*w-1), h if step == 6 else 1.0)[1]
            z = tuple((1-abs(y))*i for i in self.label)
        now = tuple(T*i for i in z), T*y-a+b
        if step < 8:
            return now
        goal = tuple(T*(1-abs(2*t-1))*i for i in self.label), 2*t-1
        return mix(now, goal, h) if step == 8 else goal


def sample(grid, f):
    return [f(t) for t in grid]


def bill(row, P, d, c):
    s = 0.0
    for a, b in zip(row, row[1:]):
        s += d*sum(abs(x-y) for x, y in zip(a[0], b[0]))+P*abs(a[1]-b[1])
        s += c*abs(level(a)-level(b))
    return s


def random_play(rng, faces, turns):
    """Random legal corners, often with deep trips from the top to the bottom."""
    poses, face = [(ZERO, -1.0)], None
    face = rng.choice(faces)
    deep = rng.random() < .5
    for i in range(turns):
        y = rng.choice((-1, 1))*rng.choice((0, 0, rng.random(), .9+.1*rng.random(), 1))
        if deep:
            y = (1-.2*rng.random()*rng.random())*(1 if i % 4 == 1 else -1 if i % 4 == 3 else 0)
        old = poses[-1]
        if old[1]*y < 0 or (not sum(old[0]) and not abs(old[1]) > 0):
            poses.append((spread(rng, face, 1.0), 0.0))
        used = {i for i, x in enumerate(poses[-1][0]) if x > 0}
        face = rng.choice([f for f in faces if used <= f])
        size = (1-abs(y))*(1 if rng.random() < .6 else rng.random())
        if not deep and rng.random() < .1:
            y = size = 0.0
        poses.append((spread(rng, face, size), float(y)))
    if poses[-1][1] < 0:
        poses.append((spread(rng, face, 1.0), 0.0))
    poses.append((ZERO, 1.0))
    times = sorted(rng.random() for _ in poses[2:])
    times = [0.0]+times+[1.0]
    # keep corners apart so that slopes stay moderate
    n = len(times)-1
    times = [.3*t+.7*i/n for i, t in enumerate(times)]
    return Play([(t, z, y) for t, (z, y) in zip(times, poses)])


def spread(rng, face, size):
    w = {i: rng.random()**3 for i in face if rng.random() < .8}
    if not w:
        w = {min(face): 1.0}
    total = sum(w.values())
    return tuple(size*w.get(i, 0)/total for i in range(LABELS))


def nudge(rng, g, e):
    """A nearby play with the same supports, and its uniform distance."""
    new = []
    for i, (t, z, y) in enumerate(g.c):
        if 0 < i < len(g.c)-1:
            z = tuple(x*(1-e*rng.random()) for x in z)
            y = y*(1-e*rng.random())
        new.append((t, z, y))
    h = Play(new)
    return h, max(far(a[1:], b[1:]) for a, b in zip(g.c, new))


def legal(row, faces):
    for z, y in row:
        used = {i for i, x in enumerate(z) if x > 1e-12}
        if sum(z)+abs(y) > 1+TINY or not any(used <= f for f in faces):
            return False
    return abs(row[0][1]+1) < TINY and abs(row[-1][1]-1) < TINY


def times_of(g):
    return sorted({i/GRID for i in range(GRID+1)} | set(g.times))


class Glued(unittest.TestCase):
    def test_bills(self):
        """No stage raises a bill, every play stays legal and ends canonically."""
        rng = random.Random(11)
        seen = {'center': 0, 'turned': 0, 'shrunk': 0, 'plain': 0}
        for faces in (SQUARE, HOLLOW, PATH):
            for n in range(70):
                g = random_play(rng, faces, rng.randint(1, 7))
                P, d, c = rng.choice(((1, 1, 4.5), (.25, 1, 3.2), (3, 1, 8.9), (1, 2, 2.0)))
                kappa = (2*P+3*d-c)/(2*(P+d))
                m = Motion(g, kappa)
                E = g.bill(P, d, c)
                grid = times_of(g)
                last = None
                for step in range(Motion.STEPS):
                    for h in (0.0, .3, .8, 1.0):
                        row = sample(grid, lambda t: m.at(step, h, t))
                        self.assertTrue(legal(row, faces), (step, h))
                        self.assertLessEqual(bill(row, P, d, c), E+TINY, (step, h))
                        if h == 0 and last:
                            gap = max(far(a, b) for a, b in zip(row, last))
                            self.assertLess(gap, 1e-7, step)
                    last = row
                kind = ('center' if g.R <= 1e-12 else 'turned' if g.k <= 1e-12
                        else 'shrunk' if m.s > 0 else 'plain')
                seen[kind] += 1
        print(seen)
        self.assertTrue(all(seen.values()))

    def test_near_center(self):
        """Stage C and its radial terms obey the explicit bound near offset zero."""
        rng = random.Random(5)
        worst, cases = 0.0, 0
        for faces in (SQUARE, HOLLOW, PATH):
            tries = 0
            while tries < 25:
                g = random_play(rng, faces, rng.randint(3, 7))
                if g.k > 0:
                    continue
                tries += 1
                slope = g.steep()
                for kappa in (1.0, .4, .1):
                    base = Motion(g, kappa)
                    for e in (.1, .01, .001):
                        q, dist = nudge(rng, g, e)
                        self.assertLessEqual(abs(q.R-g.R), dist+TINY)
                        self.assertLessEqual(q.k, 2*dist+TINY)
                        m = Motion(q, kappa)
                        eta = dist*(1+2/kappa)
                        limit = 6*dist+6*dist/kappa+2*min(2, slope*eta)
                        for step in range(3, Motion.STEPS):
                            for h in (0.0, .5, 1.0):
                                gap = max(far(m.at(step, h, t), base.at(step, h, t))
                                          for t in (i/40 for i in range(41)))
                                self.assertLessEqual(gap, limit+TINY)
                                worst = max(worst, gap/limit)
                                cases += 1
                        # Stage A is Lipschitz
                        for t in (i/40 for i in range(41)):
                            self.assertLessEqual(far(m.at(0, 1.0, t), base.at(0, 1.0, t)),
                                                 8*dist+TINY)
        print(cases, 'comparisons, largest share of the bound', round(worst, 3))

    def test_fixed(self):
        """H returns canonical plays to themselves and keeps label and half."""
        rng = random.Random(3)
        for _ in range(40):
            v = spread(rng, {0, 1}, 1.0)
            rho = rng.choice((0.0, 1e-3, .2, .7, 1.0))
            g = Play([(0.0, ZERO, -1.0), (.5, tuple(rho*x for x in v), 0.0), (1.0, ZERO, 1.0)])
            m = Motion(g, rng.choice((.05, .5, 1.0)))
            for step in range(Motion.STEPS):
                for h in (0.0, .5, 1.0):
                    for i in range(41):
                        z, y = m.at(step, h, i/40)
                        self.assertGreaterEqual(y*(2*i/40-1), -TINY)
                        x = sum(z)
                        self.assertLess(max(abs(a-x*b) for a, b in zip(z, v)), TINY)
            for i in range(41):
                self.assertLess(far(m.at(9, 1.0, i/40), g.at(i/40)), 1e-6)


if __name__ == '__main__':
    unittest.main()
