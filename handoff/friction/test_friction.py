"""Statics by brute force against the formulas of research/puzzles/friction.md.

A part is HELD when contact forces inside their friction cones balance the push.
That is a linear program, solved here by a small simplex. No formula from the
note is used to decide it. Run: python3 -B lab/test_friction.py
"""
import itertools
import math
import random
import numpy as np

rnd = random.Random(7)
U = rnd.uniform
tan, atan, cos, sin = math.tan, math.atan, math.cos, math.sin


def feasible(G, w, tol=1e-9):
    """Is there x >= 0 with G x = w?  Phase one of the simplex method, Bland's rule."""
    G, w = np.array(G, float), np.array(w, float)
    s = np.where(w < 0, -1.0, 1.0)
    A, b = G * s[:, None], w * s
    m, n = A.shape
    T = np.hstack([A, np.eye(m), b[:, None]])
    z = np.concatenate([-A.sum(0), np.zeros(m), [-b.sum()]])
    base = list(range(n, n + m))
    for _ in range(5000):
        js = np.nonzero(z[:n] < -tol)[0]
        if not len(js):
            break
        j = js[0]
        rows = [i for i in range(m) if T[i, j] > tol]
        if not rows:
            break
        i = min(rows, key=lambda r: (T[r, -1] / T[r, j], base[r]))
        T[i] /= T[i, j]
        for r in range(m):
            if r != i:
                T[r] -= T[r, j] * T[i]
        z -= z[j] * T[i]
        base[i] = j
    return -z[-1] <= 1e-7 * max(1.0, abs(b).sum())


def edge(p, n, t, mu):
    f = (n[0] + mu * t[0], n[1] + mu * t[1])
    return (f[0], f[1], p[0] * f[1] - p[1] * f[0])


def held(contacts, push, mu):
    """Plane statics. contacts = (point, unit normal into the part); push = (Fx, Fy, moment)."""
    G = [edge(p, n, (-n[1], n[0]), q) for p, n in contacts for q in (mu, -mu)]
    return feasible(np.array(G).T, [-v for v in push])


def threshold(test, lo=0.0, hi=64.0, steps=40):
    """Smallest value at which a growing yes/no test turns true."""
    if not test(hi):
        return math.inf
    for _ in range(steps):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if test(mid) else (mid, hi)
    return hi


def same(name, got, want, tol=2e-4):
    ok = got == want or abs(got - want) <= tol * max(1, abs(want))
    assert ok, f"{name}: brute force {got:.5f}, formula {want:.5f}"


# (a) drawer, exact geometry -------------------------------------------------
def drawer(L, W, g, turn=1):
    """Tilted L by W part in a channel of width W + 2g. Travel is +y."""
    lo, hi = 0.0, math.atan2(L, W)
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if W * cos(mid) + L * sin(mid) < W + 2 * g else (lo, mid)
    q = turn * lo
    rot = lambda x, y: (x * cos(q) - y * sin(q), x * sin(q) + y * cos(q))
    a, b = rot(W / 2, -turn * L / 2), rot(-W / 2, turn * L / 2)
    return [(a, (-1, 0)), (b, (1, 0))], rot


def drawer_formula(L, W, g, e, s):
    D = math.hypot(L, W)
    q = math.asin((W + 2 * g) / D) - math.asin(W / D)
    Lg = math.sqrt(L * L - 4 * g * (W + g))
    return Lg, e * cos(q) - s * sin(q)


def check_drawer(rule, n=40):
    for _ in range(n):
        L, W, g = U(10, 60), U(5, 40), U(0.05, 0.8)
        e, s = U(1, 50), U(-L / 2, L / 2)
        con, rot = drawer(L, W, g)
        x = rot(e, s)[0]
        if x < 0.5:
            continue
        got = threshold(lambda mu: held(con, (0, 1, x), mu))
        same("drawer", got, rule(L, W, g, e, s))
        # the size of the push does not matter
        for F in (1e-3, 1e4):
            assert held(con, (0, F, F * x), got * 1.01) and not held(con, (0, F, F * x), got * 0.99)
        # every other way to lie in the channel holds no better
        flat = [[((W / 2, y), (-1, 0)) for y in (-L / 2, L / 2)], [((-W / 2, y), (1, 0)) for y in (-L / 2, L / 2)]]
        for other in flat + [drawer(L, W, g, -1)[0]] + [[c] for c in con]:
            assert threshold(lambda mu: held(other, (0, 1, x), mu)) >= got * 0.999


def true_rule(L, W, g, e, s):
    Lg, x = drawer_formula(L, W, g, e, s)
    return Lg / max(2 * x, W + 2 * g)


check_drawer(true_rule)
Lg, x = drawer_formula(40, 20, 1e-7, 25, 0)
same("small gap limit", Lg / (2 * x), 40 / 50, 1e-6)
for _ in range(200):                       # sliding forward is possible exactly below L'/(2x)
    L, W, g, e, mu = U(10, 60), U(5, 40), U(0.05, 0.8), U(1, 50), U(0.05, 2)
    (p, _n), (r, _m) = drawer(L, W, g)[0]
    Lg, x = drawer_formula(L, W, g, e, 0)
    N = np.linalg.solve([[-1, 1], [p[1] - mu * p[0], -r[1] - mu * r[0]]], [0, -x])
    assert (1 - mu * N.sum() >= 0) == (mu <= Lg / (2 * x)) or abs(mu - Lg / 2 / x) < 1e-6
for _ in range(40):                        # a push at an angle: W q m^2 - 2 M m + L = 0
    L, W, q = U(10, 60), U(5, 40), U(-0.6, 0.6)
    M = U(W / 2 + abs(q) * L, 60 + abs(q) * L)
    con = [((W / 2, -L / 2), (-1, 0)), ((-W / 2, L / 2), (1, 0))]
    disc = M * M - W * q * L
    want = L / (M + math.sqrt(disc)) if disc >= 0 else math.inf
    if want * abs(q) < 0.95:
        same("angled push", threshold(lambda mu: held(con, (q, 1, M), mu)), want)

# (a) duality: critical friction = gap / creep, also for a box guided on four sides
for _ in range(60):
    L, e, g = U(10, 60), U(1, 50), U(0.1, 0.6)
    ys = [-L / 2, L / 2] + [U(-L / 2, L / 2) for _ in range(3)]
    rows = [(k, k * y) for y in ys for k in (1, -1)]
    best = 0
    for a, b in itertools.combinations(rows, 2):
        M = np.array([a, b], float)
        if abs(np.linalg.det(M)) > 1e-9:
            z = np.linalg.solve(M, [g, g])
            if all(r[0] * z[0] + r[1] * z[1] <= g + 1e-9 for r in rows):
                best = max(best, e * z[1])
    same("creep", g / best, L / (2 * e), 1e-9)
for _ in range(6):
    L, W, t = U(15, 50), U(5, 20), U(2, 8)
    e, h = U(W / 2, 30), U(t / 2, 30)
    con = []
    for w in (-1, 1):                      # yaw by e presses the sides, pitch by h floor and roof
        con += [((L / 2, W / 2, w * t / 2), (0, -1, 0)), ((-L / 2, -W / 2, w * t / 2), (0, 1, 0))]
        con += [((L / 2, w * W / 2, -t / 2), (0, 0, 1)), ((-L / 2, w * W / 2, t / 2), (0, 0, -1))]

    def box(mu, con=con, e=e, h=h):
        G = []
        for p, n in con:
            for k in (mu, -mu):
                f = np.array(n, float) + [k, 0, 0]
                G.append(np.concatenate([f, np.cross(p, f)]))
        push = np.array([1.0, 0, 0])
        return feasible(np.array(G).T, -np.concatenate([push, np.cross((0, -e, h), push)]))
    worst = L / (e + h + math.sqrt((e + h) ** 2 + W * t + 2 * (W * h + t * e)))
    same("box, worst pressure", threshold(box, hi=32, steps=26), worst)
    mid = [((L / 2, W / 2, 0), (0, -1, 0)), ((-L / 2, -W / 2, 0), (0, 1, 0)),
           ((L / 2, 0, -t / 2), (0, 0, 1)), ((-L / 2, 0, t / 2), (0, 0, -1))]
    same("box, centred", threshold(lambda mu: box(mu, mid), hi=32, steps=26), L / (2 * (e + h)))

# (b) captive foot with weight G, handle at height h over the middle of the foot
for _ in range(25):
    L, t, h, G = U(10, 50), U(2, 8), U(5, 30), U(0.2, 3)
    mu, c = U(0.1, 0.95) * L / (2 * h), U(-L / 4, L / 4)     # c: weight ahead of the middle
    front, back, top = ((L / 2, -t / 2), (0, 1)), ((-L / 2, -t / 2), (0, 1)), ((-L / 2, t / 2), (0, -1))
    anyhow = lambda F: any(held([front, k], (F, -G, -F * h - G * c), mu) for k in (back, top))
    want = G * max(mu, (mu * t / 2 + c) / (L / (2 * mu) - h))
    same("foot, force", threshold(lambda F: not anyhow(F), hi=want * 4 + 5), want, 1e-3)
    assert held([front, top], (1e5, -G, -1e5 * h), 1.02 * L / (2 * h))

# (c) ramp and follower, both directions -------------------------------------
def ramp_held(a, m1, m2, m3, push, load, d=0.0, l=1.0, w=0.0, x=0.0):
    """Driver slides along x, follower along y. push on the driver, load down on the follower.
    The follower is w wide, its guide l long and d above the tip, which is x ahead of its middle."""
    n, t = (sin(a), cos(a)), (cos(a), -sin(a))
    face = [(n[0] + k * t[0], n[1] + k * t[1]) for k in (m1, -m1)]
    G0 = [(-f[0], -f[1], f[0], f[1], x * f[1]) for f in face] + [(k, 1, 0, 0, 0) for k in (m3, -m3)]
    for far in (-1, 1):                    # leaning between both walls, or flat on the far one
        G = G0 + [(0, 0, -s, k, s * w / 2 * k + s * y)
                  for y, s in ((d, 1), (d + l, far)) for k in (m2, -m2)]
        if feasible(np.array(G).T, (-push, 0, 0, load, 0)):
            return True
    return False


def guide_drag(mu, d, l, w, x):
    """Drag of the follower's guide per unit of side force."""
    return mu * max(1, (l + 2 * d - mu * w) / (l - 2 * mu * x))


for _ in range(40):
    m1, m2, m3 = U(0.05, 0.9), U(0.05, 0.9), U(0.05, 0.9)
    f1, f2, f3 = atan(m1), atan(m2), atan(m3)
    lim = threshold(lambda a: ramp_held(a, m1, m2, m3, 1, 0), hi=math.pi / 2 - 1e-6)
    same("ramp locks", lim, math.pi / 2 - f1 - f2)
    back = threshold(lambda a: not ramp_held(a, m1, m2, m3, 0, 1), hi=math.pi / 2 - 1e-3)
    same("ramp pushed back", back, f1 + f3)
    a = U(0.1, 0.9) * lim
    got = threshold(lambda F: not ramp_held(a, m1, m2, m3, F, 1), lo=tan(a), hi=1e4, steps=50)
    same("ramp force", got, sin(a + f1 + f3) * cos(f2) / (cos(f3) * cos(a + f1 + f2)), 1e-3)
    d, l = U(0, 20), U(5, 30)              # tip d below its guide
    w = U(0, min(20, 0.9 * l / m2))
    x = U(-w / 2, w / 2)
    lim = threshold(lambda a: ramp_held(a, m1, m2, m3, 1, 0, d, l, w, x), hi=math.pi / 2 - 1e-6)
    same("ramp, low tip", lim, max(0, math.pi / 2 - f1 - atan(guide_drag(m2, d, l, w, x))))
for deg, below, sim in ((45, 6, 0.36), (45, 12, 0.28), (35, 6, 0.47)):
    a = math.radians(deg)                  # a separate dynamic simulation: tip of radius 1, 10 wide, guide 20
    f = lambda mu: a + atan(mu) + atan(guide_drag(mu, below + cos(a), 20, 10, -4 - sin(a))) >= math.pi / 2
    assert abs(threshold(f, hi=2) / sim - 1) < 0.05
for mu in (0.40, 0.43):                    # one ramp both ways only below sqrt(2) - 1
    both = [a for a in range(1, 90) if not ramp_held(math.radians(a), mu, mu, mu, 1, 0)
            and not ramp_held(math.radians(a), mu, mu, mu, 0, 1)]
    assert bool(both) == (mu < math.sqrt(2) - 1), (mu, both)

# (d) a row round a bend, and closed rings -----------------------------------
def corner(d, mu):
    """Largest push held at one corner of turn d when the next part pushes back with 1."""
    u1, u2 = (1, 0), (cos(d), sin(d))
    n, t = (-sin(d / 2), cos(d / 2)), (cos(d / 2), sin(d / 2))
    G = [(n[0] + k * t[0], n[1] + k * t[1]) for k in (mu, -mu)]
    return threshold(lambda F: not feasible(np.array(G).T, (u2[0] - F * u1[0], u2[1] - F * u1[1])), lo=1, hi=1e4, steps=50)


for _ in range(20):
    mu, turn, n = U(0.1, 0.7), U(0.5, 3.1), rnd.randint(2, 9)
    d = turn / n
    got = corner(d, mu)
    same("corner", got, cos(d / 2 - atan(mu)) / cos(d / 2 + atan(mu)), 1e-3)
    assert got ** n >= math.exp(mu * turn) * 0.9999
same("smooth bend", corner(math.pi / 400, 0.5) ** 400, math.exp(0.5 * math.pi), 2e-3)


def ring(n, mu, F, gap_at=None):
    """Ring of n parts, finger pushes part 0. Unknown: squeeze between neighbours, wall forces."""
    G = []
    for i in range(n):                     # squeeze between part i and part i + 1
        if i == gap_at:
            continue
        a = 2 * math.pi * (i + 0.5) / n
        u, col = (-sin(a), cos(a)), np.zeros(2 * n)
        col[2 * i:2 * i + 2] = (-u[0], -u[1])
        k = (i + 1) % n
        col[2 * k:2 * k + 2] += u
        G.append(col)
    for i in range(n):
        a = 2 * math.pi * i / n
        for k in (mu, -mu):                # squeezed parts lie on the outer wall, and only there
            col = np.zeros(2 * n)
            col[2 * i:2 * i + 2] = (-cos(a) - k * sin(a), -sin(a) + k * cos(a))
            G.append(col)
    w = np.zeros(2 * n)
    w[1] = -F
    return feasible(np.array(G).T, w)


assert ring(10, 0.2, 1000)                                   # no slack: squeeze can hold any push
assert not any(ring(10, 0.9, 1000, j) for j in range(10))    # slack anywhere: no push is held

# (e) rotor with an outer bearing --------------------------------------------
angles = np.linspace(-1.55, 1.55, 20001)
for _ in range(20):
    r, R = U(5, 40), U(0.05, 0.9)
    def stuck(mu):
        N, T = np.cos(angles), np.sin(angles)                # reaction to a unit push, contact anywhere
        ok = np.abs(T) <= mu * N
        return (r * T[ok]).max() >= R * r
    same("rotor", threshold(stuck), R / math.sqrt(1 - R * R), 1e-3)

# (f) tipping ------------------------------------------------------------------
for _ in range(25):
    b, H, mu = U(5, 40), U(5, 60), U(0.1, 1.2)
    feet = [((-b / 2, -H / 2), (0, 1)), ((b / 2, -H / 2), (0, 1))]
    off = threshold(lambda q: not held(feet, (sin(q), -cos(q), 0), mu), hi=1.5)
    same("tilt", tan(off), min(mu, b / H), 1e-3)
    L, t, h = U(10, 50), U(2, 8), U(1, 20)
    foot = [((L / 2, -t / 2), (0, 1)), ((-L / 2, -t / 2), (0, 1)), ((-L / 2, t / 2), (0, -1))]
    lies = lambda q: any(held(c, (sin(q), -cos(q), -sin(q) * h), mu) for c in (foot[:2], [foot[0], foot[2]]))
    want = atan(max(mu, mu * mu * t / (L - 2 * mu * h))) if L > 2 * mu * h else math.inf
    if want == math.inf:
        assert lies(1.5705)
    else:
        same("captive part, tilt", threshold(lambda q: not lies(q), hi=1.5707), want, 1e-3)

# (g) graphs of moves ----------------------------------------------------------
def dist(E, s):
    d, todo = {s: 0}, [s]
    for v in todo:
        for a, b in E:
            if a == v and b not in d:
                d[b] = d[v] + 1
                todo.append(b)
    return d


lost = 0
for _ in range(400):
    n = rnd.randint(3, 7)
    pairs = [(rnd.randrange(i), i) for i in range(1, n)] + [tuple(rnd.sample(range(n), 2)) for _ in range(2)]
    crit = {}
    for a, b in pairs:
        crit[a, b], crit[b, a] = U(0.2, 1), U(0.2, 1)
    before = dist(crit, 0)
    for mu in (0.1, 0.3, 0.45, 0.6, 0.8):
        E = {k for k, c in crit.items() if c > mu}
        d = dist(E, 0)
        assert all(d[v] >= before[v] for v in d)             # friction makes no short cut
        before = {v: d.get(v, math.inf) for v in range(n)}
        back = all(0 in dist(E, v) for v in d)               # can the player always return?
        loops = all(a in dist(E, b) for a, b in E if a in d)
        assert back == loops
        lost += not back
        if min(crit.values()) > mu:
            assert E == set(crit) and back
        even = {k for k in crit if crit[min(k), max(k)] > mu}   # both directions equally hard
        assert all(0 in dist(even, v) for v in dist(even, 0))
        tree = {k for k in crit if k in pairs[:n - 1] or k[::-1] in pairs[:n - 1]}
        seen = dist(E & tree, 0)
        trap = any(crit[b, a] <= mu < crit[a, b] for a, b in pairs[:n - 1] if a in seen)
        assert trap == (not all(0 in dist(E & tree, v) for v in seen))
    route = max((mu for mu in crit.values() if n - 1 in dist({k for k, c in crit.items() if c >= mu}, 0)))
    wide = {0: math.inf}                   # widest route by relaxation
    for _r in range(n):
        for (a, b), c in crit.items():
            if a in wide:
                wide[b] = max(wide.get(b, 0), min(wide[a], c))
    assert wide[n - 1] == route
assert lost > 50

# worked example: one Latchkey plate, pushed with one finger --------------------
PLATE = dict(N=7, hole=10, points=3, start=307,
             slot="0000000000101000010100111110010001001011100000000",
             back="1000111010000110000010000000000000100000001110001",
             front="1110101010000001100000000000000000100000001110001")


def latchkey(b, c):
    """Every arrow (from, to, critical friction). c is keyed by (way, pushed in)."""
    N, step = b["N"], [(0, 1), (1, 0), (0, -1), (-1, 0)]
    cells = lambda k: {(i % N, i // N) for i, v in enumerate(b[k]) if v == "1"}
    add = lambda p, q: (p[0] + q[0], p[1] + q[1])
    wall, e, h = (cells("back"), cells("front")), b["points"], (b["hole"] % N, b["hole"] // N)
    slot, sure = cells("slot") | {add(h, step[e])}, math.inf
    s = b["start"]
    todo, arrows = [((s // 8 % N, s // 8 // N), s // 2 % 4, s % 2)], []
    for u in todo:
        p, d, z = u
        out = []
        if add(p, step[d]) not in wall[1 - z]:
            out.append(((p, d, 1 - z), sure))
        for q in ((d + 1) % 4, (d + 3) % 4):
            side = add(p, step[q])
            if side not in wall[z] and add(side, step[d]) not in wall[z]:
                out.append(((p, q, z), sure))
        for k in range(4):
            way, q = ("along", "across", "heel", "across")[(k - d) % 4], add(p, step[k])
            while q in slot and add(q, step[d]) not in wall[z]:
                out.append(((q, d, z), c[way, z]))
                q = add(q, step[k])
        if (p, d) in ((h, e), (add(h, step[e]), (e + 2) % 4)):
            out.append(("out", sure))
        todo += [v for v, _c in out if v != "out" and v not in todo]
        arrows += [(u, v, k) for v, k in out]
    return todo[0], arrows


def table(numbers):
    c = dict(zip([(w, z) for w in ("along", "heel", "across") for z in (1, 0)], numbers))
    start, arrows = latchkey(PLATE, c)
    rows = []
    for mu in [0] + sorted(set(numbers)):
        E = {(u, v) for u, v, k in arrows if k > mu}
        d = dist(E, start)
        back, win = dist({(v, u) for u, v in E}, start), dist({(v, u) for u, v in E}, "out")
        here = [u for u in d if u != "out"]
        rows.append((mu, len(E), d.get("out"), len(here), sum(u not in back for u in here), sum(u not in win for u in here)))
    return rows


# from friction, moves left, shortest solution, positions in reach, no way back to the start, no way to win
assert table((.33, .27, .31, .36, .15, .15)) == [
    (0, 680, 8, 114, 0, 0), (.15, 498, 12, 114, 0, 0), (.27, 445, 12, 114, 0, 0),
    (.31, 390, 14, 114, 1, 1), (.33, 335, 16, 111, 95, 11), (.36, 282, None, 8, 0, 8)]
assert table((1.2, .51, 1.2, .65, .62, .42)) == [
    (0, 680, 8, 114, 0, 0), (.42, 580, 8, 114, 0, 0), (.51, 527, 8, 114, 0, 0),
    (.62, 445, 12, 114, 0, 0), (.65, 392, 12, 114, 0, 0), (1.2, 282, None, 8, 0, 8)]

# cases that must fail ---------------------------------------------------------
def must_fail(what, run):
    try:
        run()
    except AssertionError:
        return
    raise SystemExit("NOT CAUGHT: " + what)


must_fail("critical friction L / e", lambda: check_drawer(lambda L, W, g, e, s: L / e))
must_fail("no gap correction", lambda: check_drawer(lambda L, W, g, e, s: L / max(2 * e, W)))
con, _r = drawer(20, 15, 0.35)
assert held(con, (0, 1e6, 30e6), 0.5), "a 20 mm guide pushed 30 mm off line has to jam at 0.5"
con, _r = drawer(45, 15, 0.35)
assert not held(con, (0, 1e6, 30e6), 0.5), "a 45 mm guide must not"
assert ramp_held(math.radians(30), 0.6, 0.6, 0.6, 1, 0) and not ramp_held(math.radians(28), 0.6, 0.6, 0.6, 1, 0)
print("friction: all formulas agree with brute force, wrong formulas are caught")
