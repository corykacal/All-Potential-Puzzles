"""Build unit cube solids for pair rules and check every claim of proofs/PairSolids.lean.

There are m hidden plates, which stay in the box, and n loose plates, which can leave through the
open top. Every plate has any set of allowed places (x, z) in the window 0..X by 0..H. Hidden
plates stay below row H. For every hidden plate h and every other plate q there is any set of
forbidden relative places (place of h) - (place of q). The program builds the box and the plates
and compares them with the rules by brute force:

  whole   the box, its slabs and all parts are connected
  free    parts share no cube exactly when the rules hold (every part against the box and every
          pair of parts, at all places in the window and in the row above it)
  steps   from every arrangement that can be reached, and from random legal arrangements with any
          of the parts missing, every step of every group in all six directions is legal for the
          solids exactly when it is legal for the rules, and the same parts are gone afterwards
  builds  slabs and plates can be put together one after the other

Usage: python3 -B lab/apart/pair_solids.py [--cases 60] [--seed 1] [--draw]
"""
import argparse
import itertools
import random
import time

SIX = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


class Rules:
    """place[p]: set of (x, z). clash[h, q]: set of (dx, dz) for hidden h and any other q."""

    def __init__(self, m, n, X, H, place, clash):
        self.m, self.n, self.N, self.X, self.H = m, n, m + n, X, H
        self.place, self.clash = place, clash

    def room(self, p, a):
        top = self.H - 1 if p < self.m else self.H
        return a in self.place[p] and 0 <= a[0] <= self.X and 0 <= a[1] <= top

    def out(self, p, a):
        return p >= self.m and 0 <= a[0] <= self.X and a[1] == self.H + 1

    def agree(self, s):
        for h in range(self.m):
            if h in s:
                for q, b in s.items():
                    d = (s[h][0] - b[0], s[h][1] - b[1])
                    if q != h and d[1] >= -self.H and d in self.clash.get((h, q), ()):
                        return False
        return True

    def good(self, s):
        return all(self.room(p, a) for p, a in s.items()) and self.agree(s)

    def step(self, s, group, dx, dz):
        u = {p: (a[0] + dx, a[1] + dz) if p in group else a for p, a in s.items()}
        if not all(self.room(p, a) or self.out(p, a) for p, a in u.items()) or not self.agree(u):
            return None
        return {p: a for p, a in u.items() if not self.out(p, a)}


class Kit:
    """The solids. Plate r has the layers y = 4r (pattern) and 4r+1 (sheet). The box has the layers
    4r+2 (maze of plate r) and 4r+3 (full wall with windows for pins)."""

    def __init__(self, R):
        self.R = R
        m, N, X, H = R.m, R.N, R.X, R.H
        W = 2 * X + 2
        zones = (2 * m + 1) * N
        # one zone for every hidden plate h, later plate q and level t, and one for each maze
        self.tip = lambda h, q, t: W * (2 * (h * N + q) + t)
        self.foot = lambda r: W * (2 * m * N + r)
        pins = [(h, q, t) for h in range(m) for q in range(h + 1, N) for t in (0, 1)]
        self.lo, self.hi = (-X - 1, -1, -H - 1), (W * zones, 4 * N - 1, H)
        box = {(x, y, z) for x in range(self.lo[0], self.hi[0] + 1)
               for y in range(-1, 4 * N) for z in range(-H - 1, H + 1)}
        for r in range(N):
            for x in range(-X, W * zones):
                for z in range(-H, H + 1):
                    box -= {(x, 4 * r, z), (x, 4 * r + 1, z)}
            for h, q, t in pins:
                if h <= r < q:
                    for u in range(X + 1):
                        for z in range(H + 1):
                            box -= {(self.tip(h, q, t) + u, 4 * r + 2, z),
                                    (self.tip(h, q, t) + u, 4 * r + 3, z)}
            for a in itertools.product(range(X + 1), range(H + 1)):
                if R.room(r, a):
                    box.discard((self.foot(r) + a[0], 4 * r + 2, a[1]))
        self.box = box
        self.shape = []
        for r in range(N):
            hidden = r < m
            slot = {self.tip(h, q, t) + u for h, q, t in pins if h < r < q for u in range(-X, X + 1)}
            c = set()
            for x in range(-X, W * zones - X):
                for z in range(-H if hidden else 0, H + 1):
                    if x not in slot or z == (-H if hidden else H):
                        c.add((x, 4 * r + 1, z))
            c |= {(self.foot(r), 4 * r, 0), (self.foot(r), 4 * r + 2, 0)}
            for h in range(min(m, r)):
                bad = set(R.clash.get((h, r), ()))
                if r < m:
                    bad |= {(-dx, -dz) for dx, dz in R.clash.get((r, h), ())}
                for dx, dz in bad:
                    if abs(dx) <= X and -H <= dz <= 0:
                        c.add((self.tip(h, r, 1) + dx, 4 * r, H + dz))
                    if abs(dx) <= X and 1 <= dz <= H:
                        c.add((self.tip(h, r, 0) + dx, 4 * r, dz))
            for h, q, t in pins:
                if h == r:
                    k = self.tip(h, q, t)
                    c |= {(k, y, 0) for y in range(4 * r + 2, 4 * q)}
                    c |= {(k, 4 * q - 1, z) for z in range(H * t + 1)}
                    c.add((k, 4 * q, H * t))
            self.shape.append(c)

    def at(self, p, d):
        return {(x + d[0], y + d[1], z + d[2]) for x, y, z in self.shape[p]}

    def inside(self, c):
        return all(l <= v <= h for l, v, h in zip(self.lo, c, self.hi))

    def slab(self, j):
        return {c for c in self.box if 4 * j - 4 <= c[1] < 4 * j}


def whole(cells):
    cells = set(cells)
    if not cells:
        return False
    todo = [cells.pop()]
    while todo:
        x, y, z = todo.pop()
        for a, b, c in SIX:
            n = (x + a, y + b, z + c)
            if n in cells:
                cells.discard(n)
                todo.append(n)
    return not cells


class Tables:
    """Who meets whom, read off the cubes and remembered."""

    def __init__(self, K):
        self.K, self.one, self.two = K, {}, {}

    def box(self, p, d):
        if (p, d) not in self.one:
            self.one[p, d] = not any(c in self.K.box for c in self.K.at(p, d))
        return self.one[p, d]

    def pair(self, p, q, d):
        if (p, q, d) not in self.two:
            self.two[p, q, d] = not (self.K.at(p, d) & self.K.shape[q])
        return self.two[p, q, d]

    def free(self, a):
        return all(self.box(p, d) for p, d in a.items()) and all(
            self.pair(p, q, tuple(x - y for x, y in zip(a[p], a[q])))
            for p, q in itertools.combinations(sorted(a), 2))

    def step(self, a, group, v):
        u = {p: tuple(x + y for x, y in zip(d, v)) if p in group else d for p, d in a.items()}
        if not self.free(u):
            return None
        return {p: d for p, d in u.items() if any(self.K.inside(c) for c in self.K.at(p, d))}


def lift(s):
    return {p: (a[0], 0, a[1]) for p, a in s.items()}


def check(R, rng, count):
    K = Kit(R)
    T = Tables(K)
    X, H, N = R.X, R.H, R.N
    assert whole(K.box) and all(whole(c) for c in K.shape) and all(whole(K.slab(j)) for j in range(N + 1))
    assert all(K.inside(c) for c in K.box)
    assert all(K.inside(c) for p in range(N) for a in range(X + 1) for c in K.at(p, (a, 0, 0)))
    window = [(x, z) for x in range(X + 1) for z in range(H + 1)]
    for p in range(N):
        for a in window:
            assert T.box(p, (a[0], 0, a[1])) == R.room(p, a), ("box", p, a)
    spots = [[a for a in window if R.room(p, a)] for p in range(N)]
    wider = [s + [(x, H + 1) for x in range(X + 1) if p >= R.m] for p, s in enumerate(spots)]
    for p, q in itertools.combinations(range(N), 2):
        for a in wider[p]:
            for b in wider[q]:
                assert T.pair(p, q, (a[0] - b[0], 0, a[1] - b[1])) == R.agree({p: a, q: b}), (p, q, a, b)
                count["pairs"] += 1
    # steps
    starts = []
    for _ in range(40):
        s = {p: rng.choice(spots[p]) for p in range(N) if spots[p] and rng.random() < 0.85}
        if R.good(s):
            starts.append(s)
    seen, todo = set(), []
    for s in starts:
        k = tuple(sorted(s.items()))
        if k not in seen:
            seen.add(k)
            todo.append(s)
    while todo and len(seen) < 1500:
        s = todo.pop()
        a = lift(s)
        assert T.free(a)
        for size in range(1, len(s) + 1):
            for group in itertools.combinations(sorted(s), size):
                for v in SIX:
                    got = T.step(a, group, v)
                    want = None if v[1] else R.step(s, group, v[0], v[2])
                    assert got == (None if want is None else lift(want)), (s, group, v, got, want)
                    count["steps"] += 1
                    if want is not None:
                        k = tuple(sorted(want.items()))
                        if k not in seen:
                            seen.add(k)
                            todo.append(want)
    count["states"] += len(seen)
    # putting together
    for s in starts[:3]:
        a = lift(s)
        here = set(K.slab(0))
        for r in range(N):
            if r in a:
                x, _, z = a[r]
                if r < R.m:
                    path = [(x, t, z) for t in range(4 * N + 6)]
                else:
                    path = [(x, 0, z)] + [(x, 1, t) for t in range(z, 4 * H + 6)]
                assert all(not (K.at(r, d) & here) for d in path), ("build plate", r)
                here |= K.at(r, a[r])
            s1 = K.slab(r + 1)
            for t in range(4 * N + 6):
                assert not ({(x, y + t, z) for x, y, z in s1} & here), ("build slab", r + 1)
            here |= s1
        count["builds"] += 1
    return K


def random_rules(rng):
    m, n = rng.choice([(1, 1), (2, 0), (1, 2), (2, 1), (3, 0), (2, 2), (1, 3), (0, 2), (3, 1)])
    X, H = rng.choice([(0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (1, 3)])
    dense = rng.choice([0.5, 0.75, 1.0])
    place = [{(x, z) for x in range(X + 1) for z in range(H + 1) if rng.random() < dense}
             for _ in range(m + n)]
    some = rng.choice([0.1, 0.3, 0.6])
    clash = {(h, q): {(x, z) for x in range(-X, X + 1) for z in range(-H - 1, H + 1)
                      if rng.random() < some} for h in range(m) for q in range(m + n) if h != q}
    return Rules(m, n, X, H, place, clash)


def draw(K):
    for p, c in enumerate(K.shape):
        print("plate", p, "hidden" if p < K.R.m else "loose", len(c), "cubes")
        for y in sorted({b for _, b, _ in c}):
            print("  y =", y)
            for z in range(K.hi[2], K.lo[2] - 1, -1):
                print("   ", "".join("#" if (x, y, z) in c else "." for x in range(K.lo[0], K.hi[0] + 1)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=60)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--draw", action="store_true")
    o = ap.parse_args()
    rng = random.Random(o.seed)
    count = {"pairs": 0, "steps": 0, "states": 0, "builds": 0}
    t = time.time()
    for _ in range(o.cases):
        K = check(random_rules(rng), rng, count)
    if o.draw:
        draw(K)
    print(f"{o.cases} random rule sets, all claims hold:", count, f"{time.time() - t:.0f} s")


if __name__ == "__main__":
    main()
