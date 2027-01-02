"""One loose ball in a sealed block that is only tilted.

The program has three independent parts.

1. maze    The grid maze of proofs/OneBallTilt.lean. The ball runs in one of six axis directions
           until a closed cell stops it. The program builds the maze of a directed graph from its
           open cells, finds all rest cells by rolling the ball, and compares the plays with the
           walks of the graph.
2. plane   A valve in the plane: a point in a polygon under a slowly rotating direction of gravity.
           All numbers are whole numbers and all comparisons are exact. The outcome of a fall can
           change only at finitely many critical directions. The program uses every critical
           direction and one direction between each two neighbours, so the search covers every
           continuous rotation, with every choice at a tie.
3. space   The round valve room of research/universal/one_ball_tilt.md with a ball of radius 1,
           under random slow tilting with disturbance. This is a sample in floating point and not
           a proof.

Run:  python3 lab/one_ball_tilt.py            all parts, short
      python3 lab/one_ball_tilt.py maze|plane|space
"""
import itertools
import math
import random
import sys
from collections import deque
from functools import cmp_to_key

# ------------------------------------------------------------------ part 1: maze

AXES = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


def maze(outs):
    """outs[u] is the list of goals of the moves of position u.
    Returns (open cells, start cells, gates, place, S)."""
    base, s = [], 0
    for goals in outs:
        base.append(s)
        s += 1 + len(goals)
    total = s
    owner = {}
    cells, gates = set(), {}
    for u, goals in enumerate(outs):
        for k in range(len(goals) + 1):
            j = base[u] + k
            owner[j] = u
            top = 2 * total + 2 if k == 0 else 2 * j + 2
            cells.update((j + 1, y, j + 1) for y in range(1, top + 1))
            if k < len(goals):
                cells.add((j + 2, 1, j + 1))
            if k > 0:
                a, y = base[goals[k - 1]], 2 * j + 2
                lo, hi = min(a, j), max(a, j)
                cells.update((x + 1, y, j + 1) for x in range(lo, hi + 1))
                cells.update((a + 1, y, z + 1) for z in range(lo, hi + 1))
                gates[(a + 1, y, a + 1)] = (u, k - 1)

    def place(c):
        x, y, z = c
        if y == 1:
            return owner[z - 1]
        if y == 2 * total + 2:
            return owner[x - 1]
        return owner[(y - 2) // 2]

    starts = [(b + 1, 1, b + 1) for b in base]
    return cells, starts, gates, place, total


def roll(cells, c, d):
    while True:
        n = (c[0] + d[0], c[1] + d[1], c[2] + d[2])
        if n not in cells:
            return c
        c = n


def check_maze(outs):
    """Rolls the ball from all start cells and checks exactness. Returns sizes."""
    cells, starts, gates, place, total = maze(outs)
    todo, seen, silent = deque(starts), set(starts), {}
    while todo:
        c = todo.popleft()
        for i, d in enumerate(AXES):
            n = roll(cells, c, d)
            if c in gates and i in (2, 3):
                u, k = gates[c]
                assert place(c) == u and place(n) == outs[u][k], "wrong move"
            else:
                assert place(c) == place(n), "silent change of position"
                silent.setdefault(c, set()).add(n)
            if n not in seen:
                seen.add(n)
                todo.append(n)
    # inside one position every rest cell reaches every gate without showing a move
    for c in seen:
        reach, todo = {c}, [c]
        while todo:
            for n in silent.get(todo.pop(), ()):
                if n not in reach:
                    reach.add(n)
                    todo.append(n)
        u = place(c)
        found = {gates[x][1] for x in reach if x in gates}
        assert found == set(range(len(outs[u]))), "a move is missing"
    n, m = len(outs), sum(map(len, outs))
    assert total == n + m and len(seen) <= 6 * (n + m)
    assert len(seen) == 2 * n + 5 * m, (len(seen), n, m)
    return dict(positions=n, moves=m, rests=len(seen), open_cells=len(cells),
                box=(total, 2 * total + 2, total))


def run_maze():
    count = 0
    for n in (1, 2, 3):                           # all graphs without repeated moves
        pairs = [(a, b) for a in range(n) for b in range(n)]
        for bits in range(1 << len(pairs)):
            outs = [[] for _ in range(n)]
            for i, (a, b) in enumerate(pairs):
                if bits >> i & 1:
                    outs[a].append(b)
            check_maze(outs)
            count += 1
    rng = random.Random(1)
    last = None
    for _ in range(60):                           # random graphs, repeated moves allowed
        n = rng.randint(1, 12)
        outs = [[rng.randrange(n) for _ in range(rng.randint(0, 6))] for _ in range(n)]
        last = check_maze(outs)
        count += 1
    print(f"maze: {count} graphs exact; rest cells = 2N + 5M in each; last example {last}")
    return count


# ------------------------------------------------------------------ part 2: plane

def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


class Plane:
    """A point in a simple polygon (corners counterclockwise, integer coordinates)."""

    def __init__(self, corners):
        self.p = [tuple(c) for c in corners]
        self.n = len(self.p)
        area = sum(cross(self.p[i], self.p[(i + 1) % self.n]) for i in range(self.n))
        assert area > 0, "corners must be counterclockwise"
        for i in range(self.n):
            assert cross(self.edge(i - 1), self.edge(i)) != 0, ("flat corner", i)
            for j in range(i + 2, self.n):
                if (i, j) != (0, self.n - 1):
                    assert not self.meet(i, j), ("edges meet", i, j)
        self.dirs = self.directions()

    def edge(self, i):
        i %= self.n
        return sub(self.p[(i + 1) % self.n], self.p[i])

    def meet(self, i, j):
        a, b = self.p[i], self.p[(i + 1) % self.n]
        c, d = self.p[j], self.p[(j + 1) % self.n]
        s = lambda x: (x > 0) - (x < 0)
        o = (s(cross(sub(b, a), sub(c, a))), s(cross(sub(b, a), sub(d, a))),
             s(cross(sub(d, c), sub(a, c))), s(cross(sub(d, c), sub(b, c))))
        return o[0] * o[1] <= 0 and o[2] * o[3] <= 0 and o != (0, 0, 0, 0)

    def directions(self):
        raw = []
        for i in range(self.n):
            x, y = self.edge(i)
            raw += [(x, y), (-x, -y), (y, -x), (-y, x)]
            for j in range(self.n):
                if i != j:
                    raw.append(sub(self.p[j], self.p[i]))
        unit = set()
        for x, y in raw:
            g = math.gcd(x, y)
            unit.add((x // g, y // g))

        def half(a):
            return 0 if (a[1] > 0 or (a[1] == 0 and a[0] > 0)) else 1

        def order(a, b):
            if half(a) != half(b):
                return half(a) - half(b)
            c = cross(a, b)
            return -1 if c > 0 else (1 if c < 0 else 0)

        crit = sorted(unit, key=cmp_to_key(order))
        out = []
        for a, b in zip(crit, crit[1:] + crit[:1]):
            assert cross(a, b) > 0
            out += [a, (a[0] + b[0], a[1] + b[1])]
        return out

    # ---- one fall under a fixed direction g, all outcomes at ties

    def at_corner(self, i, g):
        """Motions that start at corner i: ('fly',), ('edge', e, end corner), or nothing."""
        i %= self.n
        a, b = self.edge(i), tuple(-c for c in self.edge(i - 1))  # the two edges, outwards
        convex = cross(a, b) > 0
        ca, cb = cross(a, g), cross(g, b)
        inside = (ca > 0 and cb > 0) if convex else (ca > 0 or cb > 0)
        if inside:
            return [("fly",)]
        out = []
        da, db = dot(a, g), dot(b, g)
        if convex:                       # the nearest edge
            if da > 0 and ca <= 0 and (db <= 0 or cb > 0 or self.near(a, b, g)):
                out.append(("edge", i, (i + 1) % self.n))
            if db > 0 and cb <= 0 and (da <= 0 or ca > 0 or self.near(b, a, g)):
                out.append(("edge", (i - 1) % self.n, (i - 1) % self.n))
        else:                            # into the solid wedge: either side that goes down
            if da > 0:
                out.append(("edge", i, (i + 1) % self.n))
            if db > 0:
                out.append(("edge", (i - 1) % self.n, (i - 1) % self.n))
        return out

    @staticmethod
    def near(a, b, g):
        """angle(a, g) <= angle(b, g), both acute"""
        return dot(a, g) ** 2 * dot(b, b) >= dot(b, g) ** 2 * dot(a, a)

    def shoot(self, i, g):
        """first boundary point on the ray from corner i: ('corner', j) or ('inner', edge)."""
        o, best, hit = self.p[i], None, None
        for e in range(self.n):
            j = (e + 1) % self.n
            if i in (e, j):
                continue
            a, d = self.p[e], self.edge(e)
            den = cross(g, d)
            if den == 0:
                continue
            w = sub(a, o)
            t, s = cross(w, d), cross(w, g)     # both over den
            if den < 0:
                t, s, den = -t, -s, -den
            if t <= 0 or s < 0 or s > den:
                continue
            if best is None or t * best[1] < best[0] * den:
                best, hit = (t, den), (("corner", e) if s == 0 else
                                       ("corner", j) if s == den else ("inner", e))
        assert hit is not None
        return hit

    def fall(self, start, g):
        """set of rest places for g that can follow from the place start.
        Places: ('c', i) a corner, ('e', i) somewhere on the level edge i."""
        rests, seen, todo = set(), set(), []
        if start[0] == "c":
            todo.append(start[1])
        else:
            e = start[1]
            todo += self.on_edge(e, g, rests)
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            moves = self.at_corner(i, g)
            for e in (i, (i - 1) % self.n):      # level edge at this corner: the ball may drift
                if dot(self.edge(e), g) == 0 and cross(self.edge(e), g) < 0:
                    todo += self.on_edge(e, g, rests)
            if not moves:
                rests.add(("c", i))
            for m in moves:
                if m[0] == "edge":
                    todo.append(m[2])
                else:
                    kind, k = self.shoot(i, g)
                    if kind == "corner":
                        todo.append(k)
                        # the ball can also pass a corner that it only touches
                    else:
                        todo += self.on_edge(k, g, rests)
        return rests

    def on_edge(self, e, g, rests):
        s = dot(self.edge(e), g)
        if s > 0:
            return [(e + 1) % self.n]
        if s < 0:
            return [e]
        if cross(self.edge(e), g) < 0:           # level: rest anywhere, or drift to an end
            rests.add(("e", e))
            return [e, (e + 1) % self.n]
        raise AssertionError("ball on an edge that gravity leaves")

    def search(self, starts):
        """all (place, direction index) that a slow rotation can reach from the start pairs"""
        k = len(self.dirs)
        seen, todo = set(starts), deque(starts)
        arcs = {}
        while todo:
            place, d = todo.popleft()
            nexts = set()
            for e in (d, (d + 1) % k, (d - 1) % k):
                for q in self.fall(place, self.dirs[e]):
                    nexts.add((q, e))
            arcs[(place, d)] = nexts
            for s in nexts:
                if s not in seen:
                    seen.add(s)
                    todo.append(s)
        return seen, arcs


def valve_plane(front=18, neck=10):
    """A valve in the plane. The tube enters from below; its outer half width grows from neck at the
    wall to front at the mouth (front > neck: undercut; front < neck: an ordinary cone).
    Returns (Plane, corners of the inlet end, corners of the outlet end)."""
    c = [
        (-4, -160), (4, -160),                   # closed end of the inlet duct
        (4, 40), (front, 40), (neck, -109),       # tube, flat front, outer side of the nozzle
        (50, -108), (86, -83),                   # lower right wall
        (102, -60), (150, -96), (156, -88), (109, -53),   # outlet duct, closed end at the right
        (120, 0), (104, 60), (60, 104), (0, 120), (-60, 104), (-104, 60), (-120, 0),
        (-104, -60), (-60, -104), (-neck, -110), (-front, 41), (-4, 41),
    ]
    return Plane(c), {0, 1}, {8, 9}


def valve_report(front, neck):
    pl, inlet, outlet = valve_plane(front, neck)
    k = len(pl.dirs)
    down = min(range(k), key=lambda i: abs(math.atan2(*pl.dirs[i]) - math.pi))

    def places(ends):
        out = []
        for i in ends:
            for d in range(k):
                if pl.fall(("c", i), pl.dirs[d]) == {("c", i)}:
                    out.append((("c", i), d))
        return out

    ins, outs = places(inlet), places(outlet)
    assert ins and outs
    hit = lambda states, ends: any(q[0] == "c" and q[1] in ends for q, _ in states)
    fwd, arcs = pl.search(ins)
    back, arcs2 = pl.search(outs)
    arcs.update(arcs2)
    rev = {}
    for a, bs in arcs.items():
        for b in bs:
            rev.setdefault(b, []).append(a)

    def can(ends):
        seen = {a for a in arcs if a[0][0] == "c" and a[0][1] in ends}
        todo = deque(seen)
        while todo:
            for a in rev.get(todo.popleft(), ()):
                if a not in seen:
                    seen.add(a)
                    todo.append(a)
        return seen

    to_out = can(outlet)
    return dict(corners=pl.n, directions=k, states=len(fwd | back),
                passes_forward=hit(fwd, outlet), passes_back=hit(back, inlet),
                stuck=len((fwd | back) - to_out))


def run_plane():
    good = valve_report(18, 10)
    cone = valve_report(7, 24)
    print("plane, undercut nozzle:", good)
    print("plane, ordinary cone  :", cone)
    assert good["passes_forward"] and not good["passes_back"] and good["stuck"] == 0
    assert cone["passes_forward"] and cone["passes_back"]
    return good, cone


# ------------------------------------------------------------------ part 3: space

R, H, CLEAR = 12.0, 5.0, 0.25           # centre sphere, height of the front plane for the centre
HOLE = math.radians(145)


def space_sample(plays=400, steps=4000, turn=1 / 40, widen=10.0, front=4.75, seed=0, dt=0.05,
                 settle=60):
    """Random slow plays in the round valve room. Each step turns the block by at most `turn`
    and then lets the ball run `settle` time steps with a random disturbance. Returns the number of
    plays in which the ball came back into the nozzle and the greatest height in the critical case."""
    import numpy as np
    rng = np.random.default_rng(seed)
    t = math.tan(math.radians(widen))
    foot = max(1.3, front - 18 * t)
    poly = np.array([(1.25, -14.0), (foot, -14.0), (front, 4.0), (1.25, 4.0)])
    q = np.array([math.sin(HOLE), 0.0, math.cos(HOLE)])
    lip = math.sqrt(169 - 1.5625)

    def push(x):
        for _ in range(3):
            # wall of the room with the hole along q
            w = x @ q
            side = x - w[:, None] * q
            s = np.linalg.norm(side, axis=1)
            n = np.linalg.norm(x, axis=1)
            in_hole = (w > 0) & (1.25 * n > 13 * s)
            # plain wall
            far = ~in_hole & (n > R) & (n < 13)
            x[far] *= (R / n[far])[:, None]
            # edge of the hole or duct
            deep = (w >= lip)
            sdir = side / np.maximum(s, 1e-12)[:, None]
            duct = deep & (s > CLEAR)
            x[duct] = w[duct][:, None] * q + CLEAR * sdir[duct]
            edge = in_hole & ~deep
            if edge.any():
                e = lip * q + 1.25 * sdir[edge]
                v = x[edge] - e
                dist = np.linalg.norm(v, axis=1)
                fix = dist < 1
                v[fix] *= (1 / np.maximum(dist[fix], 1e-9))[:, None]
                x[edge] = np.where(fix[:, None], e + v, x[edge])
            long = w > 16
            x[long] -= (w[long] - 16)[:, None] * q
            # nozzle: convex profile in the half plane (r, z)
            r = np.hypot(x[:, 0], x[:, 1])
            pt = np.stack([r, x[:, 2]], axis=1)
            best = np.full(len(x), np.inf)
            near = np.zeros_like(pt)
            inside = np.ones(len(x), bool)
            for i in range(4):
                a, b = poly[i], poly[(i + 1) % 4]
                d = b - a
                u = np.clip(((pt - a) @ d) / (d @ d), 0, 1)
                c = a + u[:, None] * d
                dist = np.linalg.norm(pt - c, axis=1)
                inside &= (d[0] * (pt[:, 1] - a[1]) - d[1] * (pt[:, 0] - a[0])) >= 0
                m = dist < best
                best[m] = dist[m]
                near[m] = c[m]
            out = pt - near
            nrm = np.maximum(np.linalg.norm(out, axis=1), 1e-12)[:, None]
            out = np.where(inside[:, None], -out, out) / nrm
            bad = (best < 1) | inside
            new = near + out
            rr = np.maximum(r, 1e-12)
            scale = np.where(bad, new[:, 0] / rr, 1.0)
            x[:, 0] *= scale
            x[:, 1] *= scale
            x[:, 2] = np.where(bad, new[:, 1], x[:, 2])
        return x

    g = rng.normal(size=(plays, 3))
    g /= np.linalg.norm(g, axis=1)[:, None]
    x = np.tile(np.array([0.0, 0.0, R]), (plays, 1))
    g[:] = (0, 0, 1)                      # the ball starts at the front pole, outside the nozzle
    entered = np.zeros(plays, bool)
    flat_max = -np.inf
    aim = g.copy()
    for step in range(steps):
        if step % 40 == 0:                # new far goal direction; a part of them are special
            aim = rng.normal(size=(plays, 3))
            k = rng.random(plays)
            aim[k < .25] = (0, 0, -1)
            aim[(k >= .25) & (k < .5), 2] = 0
            aim[(k >= .5) & (k < .65)] = q
            aim /= np.linalg.norm(aim, axis=1)[:, None]
        move = aim - (aim * g).sum(1)[:, None] * g
        ln = np.linalg.norm(move, axis=1)
        ang = np.minimum(turn, np.arctan2(ln, (aim * g).sum(1)))
        g = np.cos(ang)[:, None] * g + np.sin(ang)[:, None] * move / np.maximum(ln, 1e-12)[:, None]
        g /= np.linalg.norm(g, axis=1)[:, None]
        wob = rng.normal(size=(plays, 3))
        wob *= (turn * rng.random(plays) / np.linalg.norm(wob, axis=1))[:, None]
        h = g + wob
        h /= np.linalg.norm(h, axis=1)[:, None]
        flat = np.abs(h[:, 2]) < 2 * turn
        low = x[:, 2] < 1.2
        for _ in range(settle):
            x = push(x + dt * h)
            r = np.hypot(x[:, 0], x[:, 1])
            entered |= (r < 1.0) & (x[:, 2] < 4.3)
            m = flat & low & ~entered
            if m.any():
                flat_max = max(flat_max, float(x[m, 2].max()))
    return int(entered.sum()), flat_max


def run_space():
    bad, high = space_sample()
    print(f"space, undercut nozzle: {bad} of 400 random slow plays came back; "
          f"greatest height reached from low places with level gravity {high:.2f} (bound 2.85)")
    worse, _ = space_sample(plays=200, steps=2000, widen=-10.0, front=1.75)
    print(f"space, ordinary cone  : {worse} of 200 random slow plays came back")
    assert bad == 0 and worse > 0 and high < 2.85
    return bad, worse, high


if __name__ == "__main__":
    parts = sys.argv[1:] or ["maze", "plane", "space"]
    for name in parts:
        {"maze": run_maze, "plane": run_plane, "space": run_space}[name]()
