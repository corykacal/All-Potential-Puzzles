"""Machines with endless bars: one dial with finitely many places and bars with places 0, 1, 2, ...

A pose is (q, x1, ..., xk). `dial` maps each dial place to its neighbours. `contact[i](q, x)` says
whether bar i may stand at x while the dial is at q. A step moves one part by one place.
See research/bars/endless_bars.md.
"""
from collections import deque

# ---------------------------------------------------------------- counter machines
# Instructions: ("inc", c, p'), ("dec", c, zero, p') with c = 0 or 1. ("dec", ...) goes to `zero`
# when counter c is 0 and otherwise takes one away and goes to p'. zero may be None (stop).

COLLATZ = {
    "A": ("dec", 0, None, "B"),   # x = n, y = 0
    "B": ("dec", 0, "H", "D"),    # n = 1 was found
    "D": ("inc", 1, "E"),
    "E": ("dec", 0, "F", "G"),    # n even
    "G": ("dec", 0, "O", "D"),    # n odd
    "F": ("dec", 1, "A", "F1"),
    "F1": ("inc", 0, "F"),
    "O": ("inc", 0, "O1"), "O1": ("inc", 0, "P"),
    "P": ("dec", 1, "A", "P1"),
    "P1": ("inc", 0, "P2"), "P2": ("inc", 0, "P3"), "P3": ("inc", 0, "P"),
}


def targets(prog):
    """All transitions (state, counter, change or 'zero', next state)."""
    for p, ins in prog.items():
        if ins[0] == "inc":
            yield p, ins[1], 1, ins[2]
        else:
            if ins[2] is not None:
                yield p, ins[1], "zero", ins[2]
            yield p, ins[1], -1, ins[3]


def after(prog, conf):
    """The next configuration, or None."""
    p, *c = conf
    if p not in prog:
        return None
    ins = prog[p]
    if ins[0] == "inc":
        c[ins[1]] += 1
        return (ins[2], *c)
    if c[ins[1]] == 0:
        return None if ins[2] is None else (ins[2], *c)
    c[ins[1]] -= 1
    return (ins[3], *c)


def run(prog, conf, limit=10**6):
    """The run as a list of configurations, cut off after `limit` steps."""
    out = [conf]
    while len(out) <= limit:
        conf = after(prog, conf)
        if conf is None:
            break
        out.append(conf)
    return out


# ---------------------------------------------------------------- machines with a dial

class Machine:
    def __init__(self, dial, contact):
        self.dial = {q: tuple(n) for q, n in dial.items()}
        self.contact = contact

    def legal(self, pose):
        return all(r(pose[0], x) for r, x in zip(self.contact, pose[1:]))

    def steps(self, pose, cap=None):
        q, *x = pose
        for n in self.dial[q]:
            new = (n, *x)
            if self.legal(new):
                yield new
        for i, r in enumerate(self.contact):
            for v in (x[i] - 1, x[i] + 1):
                if v >= 0 and (cap is None or v <= cap[i]) and r(q, v):
                    yield (q, *x[:i], v, *x[i + 1:])

    def flood(self, start, cap):
        """Distances from start among all poses with x_i <= cap_i."""
        dist, queue = {start: 0}, deque([start])
        while queue:
            p = queue.popleft()
            for n in self.steps(p, cap):
                if n not in dist:
                    dist[n] = dist[p] + 1
                    queue.append(n)
        return dist


def link(dial, a, b):
    dial.setdefault(a, set()).add(b)
    dial.setdefault(b, set()).add(a)


def dial_machine(prog):
    """Theorem 1. A rest place for each state, one place for a zero test, three for each change.
    The configuration (p; a, b) is the pose (p, 3a, 3b)."""
    dial, allow = {}, {}
    for p, c, kind, n in targets(prog):
        for s in (p, n):
            dial.setdefault(s, set())
            allow[s] = ((0,), (0,))
        if kind == "zero":
            z = (p, "zero")
            allow[z] = (("end",), (0,)) if c == 0 else ((0,), ("end",))
            link(dial, p, z)
            link(dial, z, n)
            continue
        m = [(p, "turn", i) for i in range(3)]
        for i, residues in enumerate(((0, 1), (1, 2), (2, "up"))):
            allow[m[i]] = (residues, (0,)) if c == 0 else ((0,), residues)
        low, high = (p, n) if kind == 1 else (n, p)
        for a, b in zip([low] + m, m + [high]):
            link(dial, a, b)

    def contact(i):
        def rule(q, x):
            s = allow[q][i]
            return x == 0 if "end" in s else x % 3 in s or ("up" in s and x % 3 == 0 and x > 0)
        return rule
    return Machine(dial, [contact(0), contact(1)])


def star_machine(prog):
    """Theorem 2. The dial is a star whose arms have two places. Every state and every transition
    has a name, and each bar carries a name at 2*name + M*count."""
    edges = [(p, c, k, n) for p, c, k, n in targets(prog)]
    assert all(p != n for p, _, _, n in edges)
    states = sorted({s for p, _, _, n in edges for s in (p, n)})
    name = {s: i for i, s in enumerate(states)}
    name.update({e: len(states) + i for i, e in enumerate(edges)})
    period = 2 * len(name)
    dial, arms = {"c": set()}, {}

    def arm(tag, c, low, high, shift, guard, exact=False):
        """Bar c goes between name `low` at count a and name `high` at count a+shift while the
        other bar shows a name in guard (at count 0 if exact)."""
        arms[(tag, 1)] = arms[(tag, 2)] = (c, low, high, shift, guard, exact)
        link(dial, "c", (tag, 1))
        link(dial, (tag, 1), (tag, 2))

    for e in edges:
        p, c, k, n = e
        P, E, N = 2 * name[p], 2 * name[e], 2 * name[n]
        if k == -1:
            arm((e, 1), c, E, P, 1, (P,))
        else:
            arm((e, 1), c, min(P, E), max(P, E), 0, (P,))
        arm((e, 2), 1 - c, min(P, N), max(P, N), 0, (E,), k == "zero")
        if k == 1:
            arm((e, 3), c, E, N, 1, (N,))
        else:
            arm((e, 3), c, min(E, N), max(E, N), 0, (N,))

    def contact(i):
        def rule(q, x):
            if q == "c":
                return x % 2 == 0
            c, low, high, shift, guard, exact = arms[q]
            if i != c:
                return x in guard if exact else x % period in guard
            a = (x - low) // period          # x lies in [low + a*period, low + (a+1)*period)
            if a < 0:
                return False
            x -= low + a * period
            end = high - low + shift * period
            return x in (0, end) if q[1] == 1 else x <= end
        return rule

    m = Machine(dial, [contact(0), contact(1)])
    m.pose = lambda conf: ("c", 2 * name[conf[0]] + period * conf[1], 2 * name[conf[0]] + period * conf[2])
    m.states, m.period, m.edges = states, period, edges
    return m


class FourBars:
    """Theorem 2. Straight bars only: u and v with finitely many places, x and y endless.
    Poses are (u, v, x, y). The configuration (p; a, b) is the pose (rest[p, kind(b)], any, 4a, 2b)."""

    @staticmethod
    def kind(b):
        return "zero" if b == 0 else b % 4

    def __init__(self, prog):
        states = sorted({s for p, _, _, n in targets(prog) for s in (p, n)})
        kinds = ("zero", 0, 1, 3, 2)
        up = {"zero": 1, 0: 1, 1: 2, 2: 3, 3: 0}
        # the ruler u: blocks (one, rest, three) with gaps, in three regions around c1 and c2
        self.u, self.rest = [], {}
        for part in (("zero", 0), (1, 3), (2,)):
            for p in states:
                for k in part:
                    self.u += [("one", p, k), ("rest", p, k), ("three", p, k), ("gap",)]
            self.u[-1] = ("c", len([c for c in self.u if c[0] == "c"]) + 1)
        self.u.pop()
        self.region, r = [], 0
        for c in self.u:
            r += c[0] == "c"
            self.region.append(c if c[0] == "c" else "LMR"[r])
        self.rest = {c[1:]: i for i, c in enumerate(self.u) if c[0] == "rest"}
        # the ruler v: one block for each edge
        self.edges = []          # (pairs at 4a+1, pairs at 4a+3, only at a = 0, odd places of y)
        for p, c, how, n in targets(prog):
            for k in kinds:
                q = (p, k)
                if c == 0:
                    t = (n, k)
                    self.edges.append({1: ({q}, {t}, False, None), -1: ({t}, {q}, False, None),
                                       "zero": ({q, t}, set(), True, None)}[how])
                elif how == 1:
                    self.edges.append(({q, (n, up[k])}, set(), False, (k, up[k])))
                elif how == "zero" and k == "zero":
                    self.edges.append(({q, (n, k)}, set(), False, None))
                elif how == -1:
                    self.edges += [({q, (n, j)}, set(), False, (j, k)) for j in kinds if k != "zero" and up[j] == k]
        self.v = [(w, e) for e in range(len(self.edges)) for w in ("one", "rest", "three", "gap")][:-1]

    def ux(self, u, x):
        w = self.u[u][0]
        return (w in ("one", "rest", "three"), w == "one", True, w == "three")[x % 4]

    def vx(self, v, x):
        w, e = self.v[v]
        return (True, w == "one" and (x == 1 or not self.edges[e][2]), w != "gap", w == "three")[x % 4]

    def uv(self, u, v):
        (w, *q), (z, e) = self.u[u], self.v[v]
        return not (w == z in ("one", "three")) or tuple(q) in self.edges[e][w == "three"]

    def uy(self, u, y):
        r = self.region[u]
        if y % 2:
            return r == (("c", 1) if y % 8 in (1, 7) else ("c", 2))
        b = y // 2 % 4
        return b in {"L": (0,), "M": (1, 3), "R": (2,), ("c", 1): (3, 0, 1), ("c", 2): (1, 2, 3)}[r]

    def vy(self, v, y):
        w, e = self.v[v]
        return y % 2 == 0 or (w == "rest" and self.edges[e][3] == (self.kind(y // 2), self.kind(y // 2 + 1)))

    def legal(self, pose):
        u, v, x, y = pose
        return (self.ux(u, x) and self.vx(v, x) and self.uv(u, v) and self.uy(u, y) and self.vy(v, y))

    def steps(self, pose, cap):
        top = (len(self.u) - 1, len(self.v) - 1, *cap)
        for i in range(4):
            for d in (-1, 1):
                n = (*pose[:i], pose[i] + d, *pose[i + 1:])
                if 0 <= n[i] <= top[i] and self.legal(n):
                    yield n

    def pose(self, conf):
        return self.rest[conf[0], self.kind(conf[2])], 0, 4 * conf[1], 2 * conf[2]

    flood = Machine.flood


# ---------------------------------------------------------------- one endless bar

def one_bar_height(m, period, start_of_pattern, *places):
    """Theorem 4. A play between two poses, if there is one, needs no place of the bar above this."""
    return max(start_of_pattern, *places) + (m - 1) * period


# ---------------------------------------------------------------- bars without an end

def periodic_group(nodes, arcs, k):
    """`arcs` are (u, v, shift) with k numbers in a shift. Returns (potential, root, generators by root): v can be reached from
    u with total shift g exactly when they have one root and g - pot[v] + pot[u] is in the group."""
    near = {u: [] for u in nodes}
    for u, v, g in arcs:
        near[u].append((v, g))
        near[v].append((u, tuple(-a for a in g)))
    pot, root, gens = {}, {}, {}
    for r in nodes:
        if r in root:
            continue
        pot[r], root[r], gens[r] = (0,) * k, r, []
        queue = deque([r])
        while queue:
            u = queue.popleft()
            for v, g in near[u]:
                h = tuple(a + b for a, b in zip(pot[u], g))
                if v not in root:
                    root[v], pot[v] = r, h
                    queue.append(v)
                elif h != pot[v]:
                    gens[r].append(tuple(a - b for a, b in zip(h, pot[v])))
        gens[r] = staircase(gens[r])
    return pot, root, gens


def staircase(rows):
    """Integer row reduction. The result spans the same group and has leading places that move right."""
    rows, out = [list(r) for r in rows if any(r)], []
    width = len(rows[0]) if rows else 0
    for j in range(width):
        while True:
            live = sorted((r for r in rows if r[j]), key=lambda r: abs(r[j]))
            if len(live) < 2:
                break
            a = live[0]
            for r in live[1:]:
                f = r[j] // a[j]
                for i in range(width):
                    r[i] -= f * a[i]
        if live:
            out.append(live[0])
            rows = [r for r in rows if r is not live[0]]
        rows = [r for r in rows if any(r)]
    return [tuple(r) for r in out]


def in_group(v, stairs):
    v = list(v)
    for r in stairs:
        j = next(i for i, a in enumerate(r) if a)
        if any(v[:j]) or v[j] % r[j]:
            return False
        f = v[j] // r[j]
        v = [a - f * b for a, b in zip(v, r)]
    return not any(v)


# ---------------------------------------------------------------- a straight dial

def window(tracks, rules, top, pose):
    """Theorem 3. The dial is a straight bar with places 0..top and only the dial touches the others.
    `tracks[i]` maps the places of part i to its neighbours and `rules[i]` is its set of legal
    (q, x). Returns the name (a, b, pieces) of the class of a pose: two legal poses can reach each
    other exactly when the names agree. The search looks at one part at a time."""
    q, xs = pose[0], pose[1:]
    a = b = q

    def piece(i, a, b):
        seen, todo = {(q, xs[i])}, [(q, xs[i])]
        while todo:
            d, x = todo.pop()
            for n in [(d - 1, x), (d + 1, x)] + [(d, y) for y in tracks[i][x]]:
                if a <= n[0] <= b and n in rules[i] and n not in seen:
                    seen.add(n)
                    todo.append(n)
        return seen

    k = range(len(xs))
    while True:
        c = [piece(i, a, b) for i in k]
        if a > 0 and all(any((a, x) in c[i] and (a - 1, x) in rules[i] for x in tracks[i]) for i in k):
            a -= 1
        elif b < top and all(any((b, x) in c[i] and (b + 1, x) in rules[i] for x in tracks[i]) for i in k):
            b += 1
        else:
            return a, b, tuple(min(p) for p in c)


# ---------------------------------------------------------------- finite bars with long plays

def snake_machine(top, width=None):
    """A straight dial with three places, a bar y with places 0..top and a bar x with places 0..width.
    Bar x creeps two places for each trip of bar y from end to end."""
    width = top if width is None else width

    def x_rule(q, x):
        return x % 2 == 0 if q == 1 else x % 4 != 3 if q == 0 else x % 4 != 1

    def y_rule(q, y):
        return q == 1 or y == (0 if q == 0 else top)
    return Machine({0: {1}, 1: {0, 2}, 2: {1}}, [x_rule, y_rule])


def longest_play(m, places):
    """The longest shortest play over all machines with a straight dial of m places and two bars with
    `places` places, for all contacts between the dial and each bar. Poses are bits of a number."""
    line, plane = range(places), places * places
    at = [(q, x, y) for q in range(m) for x in line for y in line]
    full = 1 << m * places

    def mask(test):
        return sum(1 << i for i, p in enumerate(at) if test(*p))
    xs = [mask(lambda q, x, y: t >> q * places + x & 1) for t in range(full)]
    ys = [mask(lambda q, x, y: t >> q * places + y & 1) for t in range(full)]
    left = mask(lambda q, x, y: y > 0)
    down = mask(lambda q, x, y: x > 0)
    right = mask(lambda q, x, y: y < places - 1)
    high = mask(lambda q, x, y: x < places - 1)
    best = 0
    for i, a in enumerate(xs):
        for b in ys[i:]:                       # the two bars may be exchanged
            legal = a & b
            if legal.bit_count() <= best + 1:
                continue
            todo = legal
            while todo:
                start = front = seen = todo & -todo
                todo ^= start
                n = -1
                while front:
                    n += 1
                    near = (front & left) >> 1 | (front & right) << 1 | front >> plane | front << plane
                    near |= (front & down) >> places | (front & high) << places
                    front = near & legal & ~seen
                    seen |= front
                best = max(best, n)
    return best
