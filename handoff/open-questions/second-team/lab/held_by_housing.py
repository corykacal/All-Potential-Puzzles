"""Bars held by the housing alone: constants, contacts and a small crossbar.

Checks the numbers used in research/universal/held_by_housing.md.
Run: python3 -B lab/held_by_housing.py        (about one minute, numpy only, writes no files)

Units. 200 units are the distance between two stops of a bar. A bar body is 400 wide and 200 high.
Clearance is 10 in total, so 5 on each side. With 200 units = 10 mm this is 0.25 mm on each side.
"""
from itertools import product
import numpy as np

P = 200            # from one stop to the next
A, B = 400, 200    # width and height of a bar body
E = 10             # total clearance in width and in height
H = 140            # height of a tooth above the body
RISE = 400         # height of the upper bars' middle line above the lower ones
CELL = 1200        # distance between two neighbouring bars of one layer
SIDE = 30          # side gap between two teeth at the stops
ALONG, ACROSS, UP = .42, .90, .55   # drift bounds, in units of E
REACH = 70         # a stop counts as reached within this distance
SURE = 130         # inside this distance the contact is certain


# ---------------------------------------------------------------- one bar in its channel

def rotation(w):
    """Rotation matrices for an array of rotation vectors (..., 3)."""
    w = np.asarray(w, float)
    t = np.linalg.norm(w, axis=-1)[..., None, None]
    K = np.zeros(w.shape[:-1] + (3, 3))
    K[..., 0, 1], K[..., 0, 2], K[..., 1, 2] = -w[..., 2], w[..., 1], -w[..., 0]
    K[..., 1, 0], K[..., 2, 0], K[..., 2, 1] = w[..., 2], -w[..., 1], w[..., 0]
    small = np.where(t < 1e-12, 1, t)
    return np.eye(3) + np.sin(t) / small * K + (1 - np.cos(t)) / small ** 2 * (K @ K)


def room(R, length, a=A, b=B, e=E):
    """Free play of the centre across the channel, in width and height. Negative: does not fit."""
    size = np.array([length, a, b], float)
    wide = np.abs(R) @ size
    return (a + e - wide[..., 1]) / 2, (b + e - wide[..., 2]) / 2


def captured(rng, count, length, tight=.5):
    """Random poses of a bar near the right way round. About half of them touch a wall."""
    w = rng.normal(size=(count, 3)) * np.array([E / A, E / length, E / length])
    low, high = np.zeros(count), np.full(count, 50.)
    for _ in range(50):
        mid = (low + high) / 2
        y, z = room(rotation(w * mid[:, None]), length)
        ok = (y >= 0) & (z >= 0)
        low, high = np.where(ok, mid, low), np.where(ok, high, mid)
    scale = np.where(rng.random(count) < tight, low * (1 - 1e-9), low * rng.random(count))
    R = rotation(w * scale[:, None])
    y, z = room(R, length)
    y, z = np.maximum(y, 0), np.maximum(z, 0)
    pick = lambda: np.where(rng.random(count) < .5, rng.choice([-1, 1], count), rng.uniform(-1, 1, count))
    return R, np.stack([np.zeros(count), y * pick(), z * pick()], 1)


def capture_constants(rng, count=200000):
    """Largest tilt, roll and drift over random poses, next to the proven bounds."""
    worst = {}
    for ratio in (4, 7, 20, 100):
        L = ratio * A
        R, p = captured(rng, count, L)
        corner = np.array(list(product((-L / 2, L / 2), (-A / 2, A / 2), (-B / 2, B / 2 + H))))
        drift = np.abs(np.einsum('nij,kj->nki', R - np.eye(3), corner) + p[:, None]).max((0, 1)) / E
        new = dict(tilt=max(np.abs(R[:, 1, 0]).max(), np.abs(R[:, 2, 0]).max()) * L / E,
                   roll=max(np.abs(R[:, 2, 1]).max(), np.abs(R[:, 1, 2]).max()) * A / E,
                   along=drift[0], across=drift[1], up=drift[2])
        worst = {k: max(v, worst.get(k, 0)) for k, v in new.items()}
    return worst


def barrier(rng, count=400000):
    """No rotation with an entry between the proven bound and 1/2 fits into the channel."""
    bad = 0
    for ratio in (4, 10):
        L = ratio * A
        w = rng.normal(size=(count, 3)) * rng.choice([.01, .05, .2, 1, 3], (count, 1)) \
            * np.where(rng.random((count, 1)) < .5, 1, [1, .05, .05])
        R = rotation(w)
        y, z = room(R, L)
        fits = (y >= 0) & (z >= 0)
        big = np.maximum(np.abs(R[:, 2, 0]), np.abs(R[:, 2, 1]))
        also = np.abs(R[:, 1, 0])
        near = (big <= .5) & (also <= .5)
        fine = (big <= 1.04 * E / A) & (also <= 1.04 * E / L)
        bad += int((fits & near & ~fine).sum())
    return bad


# ---------------------------------------------------------------- two teeth

def boxes_meet(c1, R1, h1, c2, R2, h2, slack=0.):
    """Do two turned boxes overlap? Separating axis test, vectorised. Columns of R are the axes."""
    C = np.einsum('nji,njk->nik', R1, R2)
    AC = np.abs(C) + 1e-12
    t = np.einsum('nji,nj->ni', R1, c2 - c1)
    hit = np.all(np.abs(t) <= h1 + np.einsum('nij,nj->ni', AC, h2) - slack, 1)
    u = np.einsum('nji,nj->ni', R2, c2 - c1)
    hit &= np.all(np.abs(u) <= h2 + np.einsum('nji,nj->ni', AC, h1) - slack, 1)
    for i in range(3):
        for j in range(3):
            i1, i2, j1, j2 = (i + 1) % 3, (i + 2) % 3, (j + 1) % 3, (j + 2) % 3
            ra = h1[:, i1] * AC[:, i2, j] + h1[:, i2] * AC[:, i1, j]
            rb = h2[:, j1] * AC[:, i, j2] + h2[:, j2] * AC[:, i, j1]
            hit &= np.abs(t[:, i2] * C[:, i1, j] - t[:, i1] * C[:, i2, j]) <= ra + rb - slack
    return hit


# A lower bar runs along x, an upper bar along y and looks down: its frame (along, across, up)
# goes to the world as (y, x, RISE - z).
FLIP = np.array([[0, 1, 0], [1, 0, 0], [0, 0, -1.]])


def tooth_low(good, where):
    """Centre and half size of the tooth of a lower bar, in bar coordinates. Cell centre at `where`."""
    x = where + (-45 if good else -155)
    return np.array([x, 0, B / 2 + H / 2]), np.array([25, 100, H / 2.])


def tooth_high(k, where):
    return np.array([where - k * P, 0, B / 2 + H / 2]), np.array([70, 100, H / 2.])


def place_low(R, p, slide, row, tooth):
    c, h = tooth
    n = len(R)
    q = p + np.stack([slide, np.full(n, row), np.zeros(n)], 1)
    return np.einsum('nij,j->ni', R, c) + q, R, np.tile(h, (n, 1))


def place_high(R, p, slide, column, tooth):
    c, h = tooth
    n = len(R)
    q = p + np.stack([slide, np.zeros(n), np.zeros(n)], 1)
    centre = np.einsum('nij,j->ni', R, c) + q
    return centre @ FLIP.T + np.array([column, 0, RISE]), FLIP @ R, np.tile(h, (n, 1))


def contacts(rng, count=200000):
    """Certain contact inside, certain gap outside, for randomly loose bars."""
    wrong_in = wrong_out = 0
    for good, k, far in product((True, False), (0, 1, 2), (0, 1)):
        n = count // 12
        LA, LB = 4 * A, 4 * A + 800
        xa, yb = far * (LA / 2 - 400), far * (LB / 2 - 1000) * (-1) ** k
        Ra, pa = captured(rng, n, LA)
        Rb, pb = captured(rng, n, LB)
        s = np.where(rng.random(n) < .3, SURE, rng.uniform(0, SURE, n))
        d = np.where(rng.random(n) < .3, SURE, rng.uniform(0, SURE, n)) * rng.choice([-1, 1], n)
        slide = s if good else P - s
        t = k * P + d
        low = place_low(Ra, pa, slide, yb, tooth_low(good, xa))
        high = place_high(Rb, pb, t, xa, tooth_high(k, yb))
        wrong_in += int((~boxes_meet(*low, *high)).sum())
        # outside: one of the two at its stop, anything for the other
        free = rng.random(n) < .5
        s2 = np.where(free, P, rng.uniform(0, P, n))
        d2 = np.where(free, rng.uniform(-2 * P, 2 * P, n), rng.choice([-1, 1], n) * rng.uniform(P, 2 * P, n))
        low = place_low(Ra, pa, s2 if good else P - s2, yb, tooth_low(good, xa))
        high = place_high(Rb, pb, k * P + d2, xa, tooth_high(k, yb))
        wrong_out += int(boxes_meet(*low, *high).sum())
    return wrong_in, wrong_out


SHARP = P - SIDE - (ALONG + ACROSS) * E   # two free bars are never both nearer than this, 156.8


def settle(t, top):
    """The map that carries every slide near a stop onto the stop and stretches the rest."""
    edge = P - SHARP
    t = np.clip(t, 0, top * P)
    k = np.floor(t / P)
    r = t - k * P
    return k * P + np.clip((r - edge) * P / (P - 2 * edge), 0, P)


def straighten(rng, count=400000):
    """Slide to the stops with the tilts kept, then undo the tilts. Counts new overlaps."""
    n = count
    Ra, pa = captured(rng, n, 4 * A, .9)
    Rb, pb = captured(rng, n, 4 * A + 800, .9)
    edge = P - SHARP
    s = np.where(rng.random(n) < .6, rng.uniform(P - edge - 2, P - SIDE + 15, n), rng.uniform(-4, P + 4, n))
    d = np.where(rng.random(n) < .6, rng.uniform(P - edge - 2, P - SIDE + 15, n), rng.uniform(0, 2 * P, n))
    good, where = tooth_low(True, 0), tooth_high(0, 0)
    test = lambda Ra, pa, s, Rb, pb, d: boxes_meet(*place_low(Ra, pa, s, 0, good), *place_high(Rb, pb, d, 0, where), 1e-7)
    free = ~test(Ra, pa, s, Rb, pb, d)
    close = free & (s < P - SIDE + 14) & (np.abs(d) < P - SIDE + 14)
    s1, d1 = settle(s, 1), settle(d, 2)
    bad = 0
    for u in np.linspace(0, 1, 11)[1:]:
        bad += int((free & test(Ra, pa, s + u * (s1 - s), Rb, pb, d + u * (d1 - d))).sum())
    def bend(R, u):
        U, _, V = np.linalg.svd((1 - u) * np.eye(3) + u * R)
        return U @ V
    out = 0
    for u in np.linspace(1, 0, 6)[1:]:
        Qa, Qb = bend(Ra, u), bend(Rb, u)
        bad += int((free & test(Qa, u * pa, s1, Qb, u * pb, d1)).sum())
        for Q, p, L in ((Qa, pa, 4 * A), (Qb, pb, 4 * A + 800)):
            y, z = room(Q, L)
            out += int(((np.abs(u * p[:, 1]) > y + 1e-9) | (np.abs(u * p[:, 2]) > z + 1e-9)).sum())
    return int(free.sum()), int(close.sum()), bad, out


# ---------------------------------------------------------------- rules

def legal(rules, v, w):
    """Every clause bar stands at a stop whose literal is true."""
    return all(v[c[k][0]] == c[k][1] for c, k in zip(rules, w))


def split(rules, n):
    """(x or y or z) becomes (x or r or y) and (y or not r or z) with a new bar r."""
    out = []
    for c in rules:
        if len(c) == 3:
            x, y, z = c
            out += [(x, (n, True), y), (y, (n, False), z)]
            n += 1
        else:
            out.append(tuple(c))
    return out, n


def graph(rules, n):
    """All legal states of a crossbar and their neighbours."""
    states = [(v, w) for v in product((False, True), repeat=n)
              for w in product(*[range(len(c)) for c in rules]) if legal(rules, v, w)]
    known = set(states)
    near = {}
    for v, w in states:
        near[v, w] = [q for i in range(n) if (q := (v[:i] + (not v[i],) + v[i + 1:], w)) in known] + \
                     [q for j in range(len(w)) for e in (-1, 1)
                      if (q := (v, w[:j] + (w[j] + e,) + w[j + 1:])) in known]
    return near


def parts_of(near):
    seen, pieces = set(), []
    for a in near:
        if a not in seen:
            todo, group = [a], {a}
            while todo:
                for b in near[todo.pop()]:
                    if b not in group:
                        group.add(b)
                        todo.append(b)
            seen |= group
            pieces.append(group)
    return pieces


def split_is_exact():
    """Over every assignment that meets the clause the hidden states are connected, and
    assignments one flip apart share a hidden state. The plain three-stop bar fails once."""
    clause = tuple((i, True) for i in range(3))
    def faults(rules, n):
        near = graph(rules, n)
        bad = 0
        for v in product((False, True), repeat=3):
            over = {s for s in near if s[0][:3] == v}
            bad += bool(over) != any(v)
            bad += len(parts_of({s: [q for q in near[s] if q in over] for s in over})) > 1
            for i in range(3):
                u = v[:i] + (not v[i],) + v[i + 1:]
                if any(v) and any(u):
                    bad += not any((u + s[0][3:], s[1]) in near for s in over)
        return bad
    return faults([clause], 3), faults(*split([clause], 3))


# ---------------------------------------------------------------- whole crossbar

class Crossbar:
    """Variable bars below along x, clause bars above along y. Poses are free in space."""

    def __init__(self, rules, n):
        self.rules, self.n, self.m = rules, n, len(rules)
        self.la, self.lb = 1200 * self.m + 1800, 1200 * n + 1800
        self.column = [CELL * j - self.la / 2 + 900 for j in range(self.m)]
        self.row = [CELL * i - self.lb / 2 + 900 for i in range(n)]
        self.teeth = [(i, j, k, b) for j, c in enumerate(rules) for k, (i, b) in enumerate(c)]

    def straight(self, v, w):
        n = self.n + self.m
        R = np.tile(np.eye(3), (n, 1, 1))
        p = np.zeros((n, 3))
        p[:, 0] = [P * x for x in v] + [P * k for k in w]
        return R, p

    def body(self, i):
        """Length of bar i and its travel."""
        return (self.la, P) if i < self.n else (self.lb, P * (len(self.rules[i - self.n]) - 1))

    def fits(self, R, p):
        """Bodies in their channels and no two teeth in touch. R: (N,3,3), p: (N,3)."""
        for i in range(self.n + self.m):
            L, top = self.body(i)
            y, z = room(R[i], L)
            if y < abs(p[i, 1]) or z < abs(p[i, 2]):
                return False
            out = np.abs(R[i, 0]) @ np.array([L, A, B]) / 2
            if p[i, 0] - out < -L / 2 - E / 2 or p[i, 0] + out > L / 2 + top + E / 2:
                return False
        lows, highs = [], []
        for i, j, k, b in self.teeth:
            q = self.n + j
            zero = np.zeros(1)
            lows.append(place_low(R[i:i + 1], p[i:i + 1], zero, self.row[i], tooth_low(b, self.column[j])))
            highs.append(place_high(R[q:q + 1], p[q:q + 1], zero, self.column[j], tooth_high(k, self.row[i])))
        join = lambda part: [np.concatenate(x) for x in zip(*part)]
        return not boxes_meet(*join(lows), *join(highs)).any()

    def solids_clear(self, v, w):
        """In the straight pose: smallest gap between any two parts, and between parts and housing."""
        R, p = self.straight(v, w)
        def boxes(i):
            L, _ = self.body(i)
            own = [(np.array([-L / 2, -A / 2, -B / 2]), np.array([L / 2, A / 2, B / 2]))]
            for a, j, k, b in self.teeth:
                if i == a:
                    c, h = tooth_low(b, self.column[j])
                    own.append((c - h, c + h))
                if i == self.n + j:
                    c, h = tooth_high(k, self.row[a])
                    own.append((c - h, c + h))
            out = []
            for lo, hi in own:
                lo, hi = lo + p[i], hi + p[i]
                if i < self.n:
                    s = np.array([0, self.row[i], 0])
                    out.append((lo + s, hi + s))
                else:
                    s = np.array([self.column[i - self.n], 0, RISE])
                    u, t = FLIP @ lo + s, FLIP @ hi + s
                    out.append((np.minimum(u, t), np.maximum(u, t)))
            return out
        all_boxes = [boxes(i) for i in range(self.n + self.m)]
        gap = lambda a, b: max((b[0] - a[1]).max(), (a[0] - b[1]).max())
        between = min(gap(a, b) for i, x in enumerate(all_boxes) for y in all_boxes[:i] for a in x for b in y)
        holes = [(np.array([-self.la / 2 - 5, y - 205, -105]), np.array([self.la / 2 + P + 5, y + 205, 105]))
                 for y in self.row]
        holes += [(np.array([x - 205, -self.lb / 2 - 5, RISE - 105]),
                   np.array([x + 205, self.lb / 2 + P * (len(c) - 1) + 5, RISE + 105]))
                  for x, c in zip(self.column, self.rules)]
        windows = [(np.array([x - 220, y - 500, 105]), np.array([x + 220, y + 500, 295]))
                   for x in self.column for y in self.row]
        spare = lambda a, h: min((a[0] - h[0]).min(), (h[1] - a[1]).min())
        wall = np.inf
        for i, own in enumerate(all_boxes):
            wall = min(wall, spare(own[0], holes[i]))
            for lo, hi in own[1:]:
                # a tooth leaves its channel through one window: cut it at the two faces of the plate
                cut = (105, 295)
                if i < self.n:
                    part = (np.array([*lo[:2], 105.]), hi)
                else:
                    part = (lo, np.array([*hi[:2], 295.]))
                side = max(min((part[0] - h[0])[:2].min(), (h[1] - part[1])[:2].min(),
                               h[1][2] - part[1][2] if i < self.n else part[0][2] - h[0][2]) for h in windows)
                wall = min(wall, side)
        return between, wall


def read(crossbar, p, old):
    """A bar shows the last stop that it reached."""
    k = np.rint(p[:, 0] / P).astype(int)
    return tuple(int(a) if abs(x - a * P) <= REACH else o for a, x, o in zip(k, p[:, 0], old))


def shake(rules, n, start, rng, steps):
    """All bars move at once at random, loosely. Returns states seen and faults."""
    bar = Crossbar(rules, n)
    near = graph(rules, n)
    v, w = start
    R, p = bar.straight(v, w)
    assert bar.fits(R, p)
    code = lambda r: (tuple(bool(x) for x in r[:n]), r[n:])
    shown = tuple(int(x) for x in v) + tuple(w)
    seen, faults, used = {code(shown)}, 0, 0
    drive = np.zeros(len(p))
    tight = np.array([[E / A, E / bar.body(i)[0], E / bar.body(i)[0]] for i in range(len(p))])
    for step in range(steps):
        if step % 40 == 0:
            drive = rng.choice([-1, 0, 1], len(p)) * rng.uniform(5, 20, len(p))
        if rng.random() < .15:      # one bar alone
            keep = np.arange(len(p)) == rng.integers(len(p))
        else:
            keep = rng.random(len(p)) < .6
        q = p + keep[:, None] * (rng.normal(size=p.shape) * [3, .6, .6])
        q[:, 0] += keep * drive
        Q = rotation(keep[:, None] * rng.normal(size=p.shape) * tight * .25) @ R
        if bar.fits(Q, q):
            R, p = Q, q
            used += 1
            new = read(bar, p, shown)
            if new != shown:
                changed = [i for i in range(len(p)) if new[i] != shown[i]]
                # any order of the changes has to be legal
                for mask in product((0, 1), repeat=len(changed)):
                    mix = list(shown)
                    for i, take in zip(changed, mask):
                        mix[i] = new[i] if take else shown[i]
                    faults += code(tuple(mix)) not in near
                faults += any(abs(new[i] - shown[i]) != 1 for i in changed)
                shown = new
                seen.add(code(shown))
    U, _, V = np.linalg.svd(R)
    return seen, faults, used


EXAMPLES = {
    'two rules on three bars': ([((0, True), (1, True), (2, True)), ((0, False), (2, True))], 3),
    'x or y or z, split': split([((0, True), (1, True), (2, True))], 3),
    'not both, and one of two': ([((0, True), (1, True)), ((1, False), (2, False))], 3),
}


def main():
    rng = np.random.default_rng(7)
    c = capture_constants(rng)
    print('largest over random captured poses (proven bound):')
    for key, bound in dict(tilt=1.03, roll=1.04, along=ALONG, across=ACROSS, up=UP).items():
        print(f'  {key:7s}{c[key]:.3f}  ({bound})')
        assert c[key] <= bound
    bad = barrier(rng)
    print('rotations that fit between the bound and 1/2:', bad)
    assert bad == 0
    a, b = contacts(rng)
    print('missed contacts inside:', a, ' contacts at the stops:', b)
    assert a == b == 0
    free, close, bad, out = straighten(rng)
    print(f'straightening {free} free pairs, {close} of them close to contact: overlaps {bad}, out of channel {out}')
    assert bad == out == 0
    one, two = split_is_exact()
    print('faults of one three-stop bar for x or y or z:', one, ' after splitting:', two)
    assert one == 1 and two == 0
    for name, (rules, n) in EXAMPLES.items():
        near = graph(rules, n)
        bar = Crossbar(rules, n)
        gaps = [bar.solids_clear(v, w) for v, w in near]
        group = max(parts_of(near), key=len)
        seen, faults = set(), 0
        for start in sorted(group)[::max(1, len(group) // 6)]:
            s, f, used = shake(rules, n, start, rng, 6000)
            seen |= s
            faults += f
        print(f'{name}: {len(near)} states, smallest gap {min(g[0] for g in gaps):.0f} between parts and '
              f'{min(g[1] for g in gaps):.0f} to the housing; shaking reached {len(seen)} of {len(group)}, faults {faults}')
        assert min(min(g) for g in gaps) >= 5 and not faults and seen <= group


if __name__ == '__main__':
    main()
