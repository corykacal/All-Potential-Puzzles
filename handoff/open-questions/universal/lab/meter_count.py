"""Checks for research/universal/meter_count.md.

A complex K of dimension n is given by its facets. The note turns it into
2n + 3 inequalities and a solid with 2n + 5 travel meters. This program
tests, in exact arithmetic,

1. the two rows of a level against every claim at random witnesses,
2. that the complex of descending claims has the homology of K over the
   field with two elements with n + 1 levels, and not in general with n,
3. canonical plays in the solid: legal, and with the stated travel,
4. disturbed plays with reversals in x and z: the value read from the play
   solves the rows, and all steps of the deformation stay legal and within
   the caps at the sampled moments.

Run  python3 -B lab/meter_count.py
"""
from fractions import Fraction as Q
from itertools import combinations
import random

TRIANGLE = [(0, 1), (1, 2), (0, 2)]
TWO_POINTS = [(0,), (1,)]
MIXED = [(0, 1, 2), (2, 3), (3, 4), (2, 4), (5,)]
SPHERE = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
PLANE = [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 5),
         (1, 2, 5), (1, 3, 4), (1, 4, 5), (2, 3, 4), (2, 3, 5)]
TORUS = [tuple(sorted(((i) % 7, (i + a) % 7, (i + 3) % 7))) for i in range(7) for a in (1, 2)]


def faces(facets):
    out = {c for f in facets for r in range(1, len(f) + 1) for c in combinations(sorted(f), r)}
    return sorted(out, key=lambda f: (len(f), f))


def up(k, p):
    return max(Q(0), min(Q(1), 3 * (Q(p) - k + 1)))


def down(k, p):
    return max(Q(0), min(Q(1), 3 * (k - Q(p))))


def settle(h, xi, p):
    """The map called eta in the note."""
    k = min(h, int(p) + 1)
    lo, hi = k - Q(2, 3) + xi, k - Q(1, 3) - xi
    if p <= lo:
        return max(Q(k - 1), p - xi)
    if p >= hi:
        return min(Q(k), p + xi)
    return k - Q(2, 3) + (p - lo) * Q(1, 3) / (hi - lo)


def code(f):
    return sum(2 ** v for v in f)


# ---------------------------------------------------------------- homology
def rank2(rows):
    pivots = {}
    r = 0
    for row in rows:
        while row:
            b = row.bit_length() - 1
            if b in pivots:
                row ^= pivots[b]
            else:
                pivots[b] = row
                r += 1
                break
    return r


def betti(simplices):
    """simplices: list by size of lists of tuples, closed under faces."""
    ranks = [0]
    for a in range(1, len(simplices)):
        index = {s: i for i, s in enumerate(simplices[a - 1])}
        ranks.append(rank2([sum(1 << index[s[:i] + s[i + 1:]] for i in range(len(s)))
                            for s in simplices[a]]))
    ranks.append(0)
    return [len(s) - ranks[i] - ranks[i + 1] for i, s in enumerate(simplices)]


def by_size(all_faces):
    top = max(map(len, all_faces))
    return [[f for f in all_faces if len(f) == r] for r in range(1, top + 1)]


def descending(all_faces, levels):
    """Simplices of the complex of descending claims, as tuples (k, F)."""
    sets = {f: frozenset(f) for f in all_faces}
    layers = [[((k, f),) for k in range(1, levels + 1) for f in all_faces]]
    while True:
        new = [s + ((k, f),) for s in layers[-1] for k in range(s[-1][0] + 1, levels + 1)
               for f in all_faces if sets[f] <= sets[s[-1][1]]]
        if not new:
            return layers
        layers.append(new)


def trim(b):
    while len(b) > 1 and b[-1] == 0:
        b = b[:-1]
    return b


# ------------------------------------------------------------------- rows
def test_rows(facets, rounds, rng):
    fs = faces(facets)
    h = max(map(len, fs))
    n = 1 + max(v for f in fs for v in f)
    W = 2 ** n - 1
    seen = [0, 0]
    for _ in range(rounds):
        e = Q(rng.randrange(0, 25), 100)
        near = rng.random() < 0.7
        p = [rng.randrange(0, h + 1) + Q(rng.randrange(-8, 9), 400) if near else
             Q(rng.randrange(0, 120 * h + 1), 120) for _ in range(n)]
        p = [min(Q(h), max(Q(0), x)) for x in p]
        for k in range(1, h + 1):
            ups = [2 ** v * up(k, p[v]) for v in range(n)]
            downs = [2 ** v * down(k, p[v]) for v in range(n)]
            for f in fs:
                passes = sum(ups) + W - code(f) <= W + e and sum(downs) + code(f) <= W + e
                true = (sum(ups[v] for v in range(n) if v not in f) <= e and
                        sum(downs[v] for v in f) <= e)
                assert passes == true
                seen[true] += 1
    assert min(seen) > 0
    return seen


# ------------------------------------------------------------------ solid
class Solid:
    def __init__(self, facets):
        fs = faces(facets)
        h = self.h = max(map(len, fs))
        n = self.n = 1 + max(v for f in fs for v in f)
        W, D = 2 ** n - 1, 2 ** n
        self.labels = [(k, f) for k in range(1, h + 1) for f in fs]
        zero = lambda x: Q(0)
        # slots: vote, blank, 1-..h-, blank, 1+..h+
        names = ["vote", None] + [(k, "-") for k in range(1, h + 1)] + [None] + [(k, "+") for k in range(1, h + 1)]
        self.names = names
        self.q = len(names)
        self.slopes = [3 * (l + 1) for l in range(self.q)]
        self.S = 3 * self.q + 3
        self.stages = []
        for v in range(n):
            ch = []
            for s in names:
                if s in ("vote", None):
                    ch.append(zero)
                elif s[1] == "-":
                    ch.append(lambda x, k=s[0], v=v: Q(2 ** v, D) * down(k, x))
                else:
                    ch.append(lambda x, k=s[0], v=v: Q(2 ** v, D) * up(k, x))
            self.stages.append((h, ch, h + 2))
        for k0, f in self.labels:
            ch = []
            for s in names:
                if s == "vote":
                    ch.append(lambda x: down(1, x))
                elif s is None or s[0] != k0:
                    ch.append(zero)
                else:
                    w = Q(W - code(f) if s[1] == "+" else code(f), D)
                    ch.append(lambda x, w=w: w * up(1, x))
            self.stages.append((1, ch, 1))
        self.M = len(self.stages)
        self.off, o = [], Q(1)
        for width, _, _ in self.stages:
            self.off.append(o)
            o += width + 1
        self.X = o
        self.P = self.q + 2                       # pieces per stage
        self.H = 2 * self.P * self.M
        self.meters = [l for l in range(self.q) if names[l] is not None]
        self.C = {l: 2 * self.M * (self.S - 1 + sum(abs(s - self.slopes[l]) for s in self.slopes))
                  for l in self.meters}
        self.allow = {l: (Q(len(self.labels) - 1) if names[l] == "vote" else Q(W, D)) for l in self.meters}
        self.base = [Q(0)]
        for _ in range(self.M):
            for s in [1] + self.slopes + [self.S]:
                self.base.append(self.base[-1] + 2 * s)
        assert len(self.meters) + 2 == 2 * (h - 1) + 5

    def place(self, z):
        """Stage, piece and distance from the bottom of the piece."""
        j = min(int(z / 2), self.P * self.M - 1)
        return j // self.P, j % self.P, z - 2 * j

    def slope(self, piece):
        return 1 if piece == 0 else self.S if piece == self.P - 1 else self.slopes[piece - 1]

    def B(self, z):
        i, a, t = self.place(z)
        return self.base[i * self.P + a] + t * self.slope(a)

    def bounds(self, z, x):
        """Allowed range of y - B(z), or None if x is not allowed."""
        i, a, t = self.place(z)
        d = min(t, 2 - t)
        if 1 <= a <= self.q:
            width, ch, _ = self.stages[i]
            p = x - self.off[i]
            if not 0 <= p <= width:
                return None
            return max(Q(-1), ch[a - 1](p) - 2 * (1 - d)), 2 * d
        if not 0 <= x <= self.X:
            return None
        kappa = 1 - t / 2 if a == 0 else Q(0) if i == self.M - 1 else t / 2
        return kappa - 1, kappa

    def legal(self, play):
        for x, y, z in play:
            b = self.bounds(z, x)
            if b is None or not b[0] <= y - self.B(z) <= b[1]:
                return False
        return True

    def travel(self, play):
        out = {"x": 0, "z": 0, **{l: 0 for l in self.meters}}
        for (x, y, z), (x1, y1, z1) in zip(play, play[1:]):
            out["x"] += abs(x1 - x)
            out["z"] += abs(z1 - z)
            for l in self.meters:
                out[l] += abs(y1 - y - self.slopes[l] * (z1 - z))
        return out

    def target_x(self, u, z):
        """The function called x-hat in the note."""
        i, a, t = self.place(z)
        bottom = 2 * self.P * i + 2
        top = bottom + 2 * self.q + 1
        here = self.off[i] + u[i]
        if bottom <= z <= top:
            return here
        if z < bottom:
            z0 = Q(0) if i == 0 else Q(bottom - 3)
            x0 = Q(0) if i == 0 else self.off[i - 1] + u[i - 1]
            return x0 + (here - x0) * (z - z0) / (bottom - z0)
        z1 = Q(self.H) if i == self.M - 1 else Q(top + 3)
        x1 = self.X if i == self.M - 1 else self.off[i + 1] + u[i + 1]
        return here + (x1 - here) * (z - top) / (z1 - top)

    def canon_y(self, u, z):
        i, a, t = self.place(z)
        if 1 <= a <= self.q:
            return self.B(z) + min(t, 2 - t) * self.stages[i][1][a - 1](u[i])
        return self.B(z)

    def canonical(self, u):
        """All break points, and a few more."""
        zs = [Q(j, 2) for j in range(2 * self.H + 1)]
        return [(self.target_x(u, z), self.canon_y(u, z), z) for z in zs]

    def charge(self, l, u):
        return sum(self.stages[i][1][l](u[i]) for i in range(self.M))


def solution(S, p, full):
    """Variables of all stages: heights p and the labels in `full` at 1."""
    return [Q(x) for x in p] + [Q(1) if lab in full else Q(0) for lab in S.labels]


def solves(S, u, e=Q(0)):
    return all(S.charge(l, u) <= S.allow[l] + (e if S.names[l] == "vote" else e / 2 ** S.n) for l in S.meters)


def disturbed(S, u, xi, zeta, rng):
    """A legal play near u. x moves only at the ends of pieces. Height runs
    back a little inside some pieces. The total backward travel is at most
    xi in x and zeta in z."""
    play = [(Q(0), Q(0), Q(0))]
    x = Q(0)
    left_x, left_z = xi, zeta
    for i, (width, ch, mem) in enumerate(S.stages):
        x = S.off[i] + u[i]
        for a in range(S.P):
            z0 = 2 * (S.P * i + a)
            if 1 <= a <= S.q and rng.random() < 0.3:
                # move x inside the strip, forward or back
                r = Q(rng.randrange(-10, 11), 100)
                new = min(S.off[i] + width, max(S.off[i], x + r))
                back = max(Q(0), x - new)
                if back <= left_x:
                    left_x -= back
                    x = new
                    play.append((x, S.B(Q(z0)), Q(z0)))
            if a in (0, S.P - 1):
                lift = Q(0)
            else:
                lift = ch[a - 1](x - S.off[i])
            extra = Q(rng.randrange(0, 3), 10) if 1 <= a <= S.q and rng.random() < 0.1 else Q(0)
            ts = [Q(j, 4) for j in range(1, 9)]
            if a < S.P - 1 and rng.random() < 0.1:
                b = Q(rng.randrange(1, 4), 4)
                if b <= left_z:
                    left_z -= b
                    c = rng.randrange(3, 8)
                    ts = ts[:c + 1] + [ts[c] - j * Q(1, 4) for j in range(1, int(4 * b) + 1)] + ts[c - int(4 * b) + 1:]
            for t in ts:
                z = z0 + t
                d = min(t, 2 - t)
                xx = x
                if a == S.P - 1 and t > 1:            # leave the strip
                    nxt = S.off[i + 1] + u[i + 1] if i + 1 < S.M else S.X
                    xx = x if nxt < x else x + (nxt - x) * (t - 1)
                play.append((xx, S.B(z) + min(d * (lift + extra), 2 * d), z))
    x, y, z = play[-1]
    play.append((S.X, y, z))
    return play


def read(S, play, xi, rng):
    """Values read from a play, at a random moment that the note allows."""
    R, top = [], Q(0)
    for _, _, z in play:
        top = max(top, z)
        R.append(top)
    out, moment = [], []
    for i, (width, ch, mem) in enumerate(S.stages):
        m = 2 * (S.P * i + 1 + mem)
        times = [t for t in range(len(play)) if m + 1 < R[t] < m + 2]
        t = rng.choice(times)
        moment.append(t)
        out.append(settle(width, xi, play[t][0] - S.off[i]))
    return out, R


def within(travel, caps):
    return all(travel[j] <= caps[j] for j in caps)


def deform(S, play, u, R, caps, rng):
    lerp = lambda a, b, s: a + (b - a) * s
    goal = [S.target_x(u, r) for r in R]
    checks = 0
    for s in (Q(1, 3), Q(1, 2), Q(1)):
        now = [(lerp(x, g, s), y, z) for (x, y, z), g in zip(play, goal)]
        assert S.legal(now) and within(S.travel(now), caps)
        checks += 1
    size = len(play)
    for a in (1, 2, rng.randrange(3, 30), size):
        ys, zs = [], []
        for t in range(size):
            win = now[max(0, t - a):t + 1]
            ys.append(max(w[1] for w in win))
            zs.append(max(w[2] for w in win))
        slid = [(g, y, z) for g, y, z in zip(goal, ys, zs)]
        assert S.legal(slid) and within(S.travel(slid), caps)
        checks += 1
    for s in (Q(1, 2), Q(1)):
        last = [(x, lerp(y, S.canon_y(u, z), s), z) for x, y, z in slid]
        assert S.legal(last) and within(S.travel(last), caps)
        checks += 1
    return checks


def test_solid(facets, rounds, rng):
    S = Solid(facets)
    fs = faces(facets)
    xi, zeta = Q(1, 12), Q(3, 4)
    stats = [0, 0, 0]
    for _ in range(rounds):
        # a random point of K: a face, a top vertex, other heights
        f = rng.choice(fs)
        p = [Q(0)] * S.n
        for v in f:
            p[v] = Q(rng.randrange(1, 12 * S.h + 1), 12)
        p[rng.choice(f)] = Q(S.h)
        true = [(k, g) for k, g in S.labels
                if all(p[v] >= k for v in g) and all(p[v] <= k - 1 for v in range(S.n) if v not in g)]
        assert true                                # h levels are enough
        full = [lab for lab in true if rng.random() < 0.6] or [rng.choice(true)]
        u = solution(S, p, full)
        assert solves(S, u)
        play = S.canonical(u)
        t = S.travel(play)
        assert S.legal(play) and t["x"] == S.X and t["z"] == S.H
        assert all(t[l] == S.C[l] + 2 * S.charge(l, u) for l in S.meters)
        stats[0] += 1
        wild = disturbed(S, u, xi, zeta, rng)
        assert S.legal(wild)
        tr = S.travel(wild)
        assert tr["x"] <= S.X + 2 * xi and tr["z"] <= S.H + 2 * zeta
        v, R = read(S, wild, xi, rng)
        assert all(tr[l] >= S.C[l] + 2 * S.charge(l, v) for l in S.meters)
        stats[1] += 1
        caps = {**tr, "x": S.X + 2 * xi, "z": S.H + 2 * zeta}
        stats[2] += deform(S, wild, v, R, caps, rng)
    return S, stats


def main():
    rng = random.Random(7)
    for name, K in (("triangle boundary", TRIANGLE), ("mixed complex", MIXED), ("projective plane", PLANE)):
        seen = test_rows(K, 120, rng)
        print(f"rows, {name}: {sum(seen)} claims tested, {seen[1]} true")
    for h in (1, 2, 3):
        xi = Q(1, 12)
        for j in range(0, 240 * h + 1):
            p = Q(j, 240)
            e = settle(h, xi, p)
            for k in range(1, h + 1):
                assert up(k, e) <= up(k, p - xi) and down(k, e) <= down(k, p + xi)
    print("corrected heights: all charges within bounds")
    for name, K in (("two points", TWO_POINTS), ("triangle boundary", TRIANGLE), ("mixed complex", MIXED),
                    ("two-sphere", SPHERE), ("projective plane", PLANE), ("torus", TORUS)):
        fs = faces(K)
        h = max(map(len, fs))
        want = trim(betti(by_size(fs)))
        got = trim(betti(descending(fs, h)))
        assert want == got
        less = trim(betti(descending(fs, h - 1))) if h > 1 else None
        print(f"homology, {name}: {want} with {h} levels, {less} with one level fewer")
    for name, K, rounds in (("two points", TWO_POINTS, 30), ("triangle boundary", TRIANGLE, 12),
                            ("mixed complex", MIXED, 2)):
        S, stats = test_solid(K, rounds, rng)
        print(f"solid, {name}: {len(S.meters) + 2} meters, {S.M} stages, height {S.H}; "
              f"{stats[0]} canonical plays, {stats[1]} disturbed plays, {stats[2]} deformed plays")


if __name__ == "__main__":
    main()
