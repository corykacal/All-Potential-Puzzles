"""Checks for bitten_discs.py. Run: python test_bitten_discs.py   (about a minute)"""
import math
import random
from fractions import Fraction as Q
from bitten_discs import DEG, Disc, covered, lens_points, separate_six_clicks, ring_passes, \
    rhombus, board_free

rnd = random.Random(5)


def design(margin=1e-3, top=1.99):
    """R = 1, D*D > 1 + (1+e)^2, as in the theorem on loops."""
    while True:
        k = rnd.uniform(2 ** .5, top)
        e = rnd.random() ** 2 * (math.sqrt(k * k - 1) - 1)
        d = Disc(1, k, e)
        if d.m < math.pi / 2 - margin and k * k > 1 + (1 + e) ** 2 + margin:
            return d


def test_free_set():
    """The closed form against points of the lens, for one bite and for two bites on each disc."""
    hit = [0, 0]
    for _ in range(250):
        disc = design()
        pts = lens_points(disc)
        for _ in range(12):
            d = rnd.uniform(2 * disc.m, max(2 * disc.m, 2.2) + .1)
            a = rnd.uniform(-d / 2, d / 2)
            b = rnd.choice([rnd.uniform(-d / 2, d / 2), disc.g(abs(a)) + rnd.uniform(-.02, .02)])
            A = [a] + ([a - math.copysign(d, a)] if rnd.random() < .5 else [])
            B = [b] + ([b - math.copysign(d, b)] if rnd.random() < .5 else [])
            free = disc.free_bites(A, B)
            bare = any(not covered(disc, A, B, x, y) for x, y in pts)
            hit[free] += 1
            if free:
                # shrink by rounding error only
                big = Disc(disc.R, disc.D, disc.e + 1e-7)
                assert all(covered(big, A, B, x, y) for x, y in pts)
            elif not bare:
                # a collision the points miss must be a very shallow one
                small = Disc(disc.R, disc.D, max(0, disc.e - .02))
                assert not small.free_bites(A, B), (disc.k, disc.e, A, B)
    print("free set:", hit, "collisions and free pairs agree")


def test_watched_point():
    """a > r and b > m is a collision, and r < m under the hypothesis on D."""
    for _ in range(200000):
        disc = design(0)
        assert disc.r < disc.m + 1e-12
        a = rnd.uniform(disc.r, math.pi) * rnd.choice((1, -1))
        b = rnd.uniform(disc.m, math.pi) * rnd.choice((1, -1))
        assert not disc.free(a + math.copysign(1e-9, a), b + math.copysign(1e-9, b))
    print("watched point: no free pair beyond r and m")


def test_star():
    """Star shape: slope inequality with the pivot c = m, the worst one, and the lemma a <= g(g(a))."""
    low = low2 = 9
    for _ in range(300000):
        disc = design(0, 2)
        t, r, m = max(disc.t, 1e-9), disc.r, disc.m
        if r <= t:
            continue
        a = t + (r - t) * rnd.random() ** rnd.choice((1, 4))
        h = (r - t) * 1e-5
        if a - h < t or a + h > r:
            continue
        slope = (disc.g(a + h) - disc.g(a - h)) / (2 * h)
        low = min(low, (m - disc.g(a) - slope * (m - a)) / (1 + abs(slope)))
        low2 = min(low2, disc.g(disc.g(a)) - a)
    assert low > -1e-5 and low2 > -1e-9
    print("star shape: least slack", low, "  a <= g(g(a)):", low2)


def grid_shape(disc, n, B1, B2, u):
    """Components with a whole position, and Euler number, of the free cells of the torus of two
    angles, u cells to a click. Cells are tested at their corners."""
    d = 2 * math.pi / n
    N = n * u
    wrap = lambda a: (a + math.pi) % (2 * math.pi) - math.pi
    o1 = [[wrap(d * (x / u - k)) for k in B1] for x in range(N)]
    o2 = [[wrap(d * (x / u - k)) for k in B2] for x in range(N)]
    ok = [[disc.free_bites(o1[x], o2[y]) for y in range(N)] for x in range(N)]
    V = sum(map(sum, ok))
    E = sum((ok[x][y] and ok[(x + 1) % N][y]) + (ok[x][y] and ok[x][(y + 1) % N])
            for x in range(N) for y in range(N))
    F = sum(ok[x][y] and ok[(x + 1) % N][y] and ok[x][(y + 1) % N] and ok[(x + 1) % N][(y + 1) % N]
            for x in range(N) for y in range(N))
    lab = {}
    comps = 0
    for s in ((x, y) for x in range(N) for y in range(N) if ok[x][y]):
        if s in lab:
            continue
        comps += 1
        st = [s]
        lab[s] = comps
        while st:
            x, y = st.pop()
            for z in (((x + 1) % N, y), ((x - 1) % N, y), (x, (y + 1) % N), (x, (y - 1) % N)):
                if ok[z[0]][z[1]] and z not in lab:
                    lab[z] = comps
                    st.append(z)
    return comps, V - E + F


def test_shape():
    """Fine grid against the complex of whole and half clicks, same components and Euler number."""
    done = 0
    while done < 40:
        n = rnd.choice((4, 5, 6))
        disc = design()
        if not (disc.m < .9 * math.pi / n and disc.t > .2 * 2 * math.pi / n / 12 * 6):
            continue
        B = [[k for k in range(n) if rnd.random() < .55] or [0] for _ in range(2)]
        fine = grid_shape(disc, n, B[0], B[1], 12)
        # whole and half clicks with the click rule
        bite = [[(x % 2 == 0 and x // 2 in b) for x in range(2 * n)] for b in B]
        N = 2 * n
        ok = [[bite[0][x] or bite[1][y] for y in range(N)] for x in range(N)]
        V = sum(map(sum, ok))
        E = sum((ok[x][y] and ok[(x + 1) % N][y]) + (ok[x][y] and ok[x][(y + 1) % N])
                for x in range(N) for y in range(N))
        F = sum(ok[x][y] and ok[(x + 1) % N][y] and ok[x][(y + 1) % N]
                and ok[(x + 1) % N][(y + 1) % N] for x in range(N) for y in range(N))
        assert fine == (1, V - E + F), (n, disc.k, disc.e, B, fine, V - E + F)
        done += 1
    print("shape: 40 pairs have the components and Euler number of the click complex")


def test_break():
    """Ten clicks: a locked ring of four Elbow Room discs turns through. Nine clicks: it cannot."""
    disc = Disc(28, 50.75, .8)
    assert ring_passes(disc, 36 * DEG) and not ring_passes(disc, 40 * DEG)
    assert disc.m + disc.r < 40 * DEG
    P, bites, sense = rhombus(disc)
    for i in range(4):
        for j in range(i):
            gap = math.dist(P[i], P[j])
            assert abs(gap - disc.D) < 1e-9 or gap > 2 * disc.R + 3
    for s in range(3601):
        assert board_free(disc, P, bites, [q * s / 100 * DEG for q in sense])
    for i in range(4):
        for way in (1, -1):
            turn = [0] * 4
            turn[i] = way * 36 * DEG
            assert not board_free(disc, P, bites, turn), (i, way)
    print("break: four discs with ten clicks turn through together, none can click alone")
    # the same path seen by points of every lens, with no use of the closed form
    for s in range(0, 37):
        turn = [q * s * DEG for q in sense]
        for i, j in ((0, 1), (1, 2), (2, 3), (3, 0)):
            w = math.atan2(P[j][1] - P[i][1], P[j][0] - P[i][0])
            A = [b + turn[i] - w for b in bites[i]]
            B = [b + turn[j] - w - math.pi for b in bites[j]]
            big = Disc(28, 50.75, .8 + 1e-9)
            assert all(covered(big, A, B, x, y) for x, y in lens_points(disc))


def test_numbers():
    assert separate_six_clicks(28, Q(203, 4), Q(4, 5))
    e = Disc(28, 50.75, .8)
    assert abs(e.worst() - 20.97 * DEG) < 1e-4
    s = e.worst()
    assert abs(e.g(s) - s) < 1e-12
    for _ in range(1000):
        d = design(0)
        z = Disc(1, d.k)
        assert abs(math.tan(z.worst() / 2) - math.tan(z.f) / 3) < 1e-7 and abs(z.m - z.f) < 1e-9


def or_disc(r):
    """Twelve clicks, neighbours at 0, 120, 240 degrees, four slots. Closed towards exactly one."""
    S = {k for k in range(12) if k % 3 != 2}
    return {n for n, w in zip("abc", (0, 4, 8)) if (w - r) % 12 not in S}


def and_disc(r):
    """Twelve clicks, neighbours at 0, 180 and 90 degrees, two opposite bites."""
    return {n for n, w in zip("abc", (0, 6, 3)) if (w - r) % 12 not in {0, 6}}


def test_gadgets():
    slot = lambda c: {n for n, w in zip("abc", (0, 4, 8)) if (w - c - 1) % 12 % 3 == 0}
    for r in range(12):
        C, C2 = or_disc(r), or_disc((r + 1) % 12)
        assert len(C) == 1 and C != C2
        assert slot(r) == set("abc") - C - C2   # only the two that change have to show a bite
    assert {frozenset(or_disc(r)) for r in range(3)} == {frozenset(x) for x in "abc"}
    sets = [and_disc(r) for r in range(12)]
    assert all("c" in s or s == {"a", "b"} for s in sets) and {"c"} in sets and {"a", "b"} in sets
    # the three arms of an OR disc brought back to the square lattice, one unit between axles
    walk = {"a": [0] * 4, "b": [120, 180, 180, 240, 180, 180],
            "c": [240, 270, 270, 180, 180, 120, 180, 270, 270]}
    P, near = [(0.0, 0.0)], set()
    for way in walk.values():
        last = 0
        for w in way:
            x, y = P[last]
            P.append((x + math.cos(w * DEG), y + math.sin(w * DEG)))
            near.add((last, len(P) - 1))
            last = len(P) - 1
    for i in range(len(P)):
        for j in range(i):
            assert (j, i) in near or math.dist(P[i], P[j]) > 1.1
    assert all(abs(v - round(v)) < 1e-9 for i in (4, 10, 19) for v in P[i])
    d = Disc(.51, 1, .003)
    assert d.m < 15 * DEG and 2 * d.R < 1.1
    print("gadgets: OR and AND discs behave as stated")


if __name__ == "__main__":
    for name, f in list(globals().items()):
        if name.startswith("test_"):
            f()
