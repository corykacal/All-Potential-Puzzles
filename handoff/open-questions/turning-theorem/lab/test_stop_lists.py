"""Tests for stop_lists.py. Run: python -B lab/test_stop_lists.py [all]

Without an argument it takes about 15 seconds. "all" adds the Helicopter Cube counts (about 40 seconds more)."""
import math
import random
import sys
from fractions import Fraction as F

from stop_lists import (EDGES, Explorer, Puzzle, bits, count_up_to_symmetry, cube_222, cube_333, equal_turns,
                        explore, helicopter_solid, jumble_prism, jumble_prism_solid, missed_gaps, pyraminx, skewb, trim)


def test_ordinary():
    """Ordinary puzzles keep one shape and stop only at whole steps."""
    for p, pieces, angles in ((cube_222(), 8, [0, 90, 180, 270]), (cube_333(), 26, [0, 90, 180, 270]),
                              (skewb(), 14, [0, 120, 240]), (pyraminx(), 11, [0, 120, 240])):
        g = explore(p)
        assert len(p.cells) == pieces and len(g.depth) == 1
        assert all(a == angles for a in g.ex.angles_used())
    two = Puzzle([(1, 0, 0), (0, 1, 0)], 0, extra=[((0, 0, 1), 0)])
    g = explore(two, labels=True)
    assert (len(g.depth), max(g.depth.values())) == (29160, 14)     # two faces of the 2x2x2


def test_three_caps():
    """Three equal caps: one short list for every spacing, whatever the depth."""
    for h in (F(1, 2), F(1, 4), F(1, 7), F(-1, 7)):
        half, deep = math.sqrt((1 + h) / 2), math.sqrt((1 + 2 * h) / 3)
        for d, want in ((F(round(1000 * (half + deep) / 2), 1000), (16, 6, 4, 10)), (F(1, 10), (13, 5, 3, 7))):
            g = explore(equal_turns(h, d))
            up, rot, _ = count_up_to_symmetry(g)
            assert (len(g.depth), rot, up, sum(g.ex.is_cross_stop(s) for s in g.depth)) == want
            angle = round(math.degrees(math.acos(h / (1 + h))), 2)
            assert angle in g.ex.angles_used()[0]
    p = equal_turns(F(1, 2), F(82, 100))
    g = explore(p, labels=True)
    assert (len(g.depth), max(g.depth.values())) == (192, 9)
    assert sum(g.ex.is_cross_stop(s) for s in g.depth) == 120
    plain = Explorer(p)
    at_home = sorted(g.depth[s] for s in g.depth
                     if sum(1 << plain.place(*g.ex.where[k]) for k in bits(s)) == plain.start)
    assert at_home == [0, 4, 4, 4, 4, 4, 4, 7, 7, 8, 8, 8]


def test_jumble_prism():
    """All published counts for the Jumble Prism, and the shorter list."""
    g = explore(jumble_prism_solid(), stops='home')
    assert count_up_to_symmetry(g) == (1847, 3671, {1: 1819, 2: 25, 4: 2, 12: 1})
    two = [s for s in g.depth if len(g.ex.open_turns(s)) > 1]
    assert count_up_to_symmetry(g, two) == (495, 967, {1: 467, 2: 25, 4: 2, 12: 1})
    assert max(g.depth[s] for s in two) == 21
    _, listed, branches = trim(g)
    assert (len(g.depth), len(listed), len(branches)) == (21985, 15181, 5761) and branches == set(two)
    short = explore(g.ex, allow=lambda ex, s: s in listed)
    assert set(short.depth) == listed and all(short.depth[s] == g.depth[s] for s in listed)
    total, bad = missed_gaps(g)
    assert total == 930 and not bad


def test_simple_rule_misses():
    """Stopping only where a crossing turn is open at once loses branches."""
    p = jumble_prism()
    g = explore(p, keep_back=False)
    assert len(g.depth) == 268618
    full = {s for s in g.depth if g.ex.is_cross_stop(s)}
    seen, layer = {g.ex.start}, [g.ex.start]
    while layer:
        new = []
        for s in layer:
            for i, _, t in g.ex.moves(s):
                if t not in seen and any(not t & g.ex.across[j] for j in p.cross_list[i]):
                    seen.add(t)
                    new.append(t)
        layer = new
    assert (len(full), len(full - seen)) == (134542, 13992)


def test_against_points():
    """An independent check with floats: pieces never overlap, and no angle between matches frees a cut."""
    rnd = random.Random(4)
    p = jumble_prism()
    g = explore(p, limit=3000)
    ex, sp = g.ex, p.sp
    cuts = [([float(x) for x in a], float(d)) for a, d in p.cuts]
    gram = [[float(x) for x in r] for r in sp.g]

    def dot(u, v):
        return sum(gram[i][i] * u[i] * v[i] for i in range(3))

    def rot(i, t, x):
        a = cuts[i][0]
        n = math.sqrt(dot(a, a))
        a = [y / n for y in a]
        w = [math.sqrt(gram[k][k]) for k in range(3)]
        u, v = [w[k] * a[k] for k in range(3)], [w[k] * x[k] for k in range(3)]
        c = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
        q = sum(y * z for y, z in zip(u, v))
        return [(math.cos(t) * v[k] + math.sin(t) * c[k] + (1 - math.cos(t)) * q * u[k]) / w[k] for k in range(3)]

    points = []
    while len(points) < 1500:
        v = [rnd.gauss(0, 1) / math.sqrt(gram[k][k]) for k in range(3)]
        r = math.sqrt(float(sp.rr) / dot(v, v))
        points.append([r * y for y in v])
    cell = {v: q for q, group in enumerate(p.pieces) for v in (p.cells[c] for c in group)}

    def holds(k, x):
        """Is the point x in the piece at place k?"""
        q, m = ex.where[k]
        back = sum_inverse(m)
        y = [sum(back[i][j] * x[j] for j in range(3)) for i in range(3)]
        return cell.get(tuple(1 if dot(a, y) > d else -1 for a, d in cuts)) == q

    memo = {}

    def sum_inverse(m):
        if m not in memo:
            from stop_lists import inverse
            memo[m] = [[float(y) for y in r] for r in inverse(sp, m)]
        return memo[m]
    for s in rnd.sample(sorted(g.depth), 12):
        for x in points[:300]:
            assert sum(holds(k, x) for k in bits(s)) == 1
        i = rnd.choice(ex.open_turns(s))
        inside = s & ex.inside[i]
        angles = [math.radians(ex.angle(i, r)) for r in ex.matches(i, inside)]
        owner = {n: next(k for k in bits(s) if holds(k, x)) for n, x in enumerate(points)}
        for t in (rnd.uniform(0, 2 * math.pi) for _ in range(6)):
            if min(abs((t - a + math.pi) % (2 * math.pi) - math.pi) for a in angles) < 0.15:
                continue
            for j in p.cross_list[i]:
                sides = {}
                for n, x in enumerate(points):
                    if inside >> owner[n] & 1:
                        y = rot(i, t, x)
                        sides.setdefault(owner[n], set()).add(dot(cuts[j][0], y) > cuts[j][1])
                assert any(len(v) == 2 for v in sides.values())


def ball(ex, start, radius, half=False):
    """Positions within so many turns of start. half=True allows half turns only."""
    far, layer = {start: 0}, [start]
    for d in range(1, radius + 1):
        new = []
        for s in layer:
            for _, r, t in ex.moves(s):
                if t not in far and (not half or ex.cosine(r) == -1):
                    far[t] = d
                    new.append(t)
        layer = new
    return far


def test_helicopter_swaps():
    """Worked example: shortest plays on the Helicopter Cube that swap two pairs of face pieces."""
    p = helicopter_solid(hidden=False)
    ex, plain = Explorer(p, labels=True), Explorer(p)
    name = [''.join(sorted(EDGES[c] + ' ' for c in p.cell_names[q[0]])).strip() for q in p.pieces]

    def play(word):
        return ex.play([(EDGES.index(e), t) for e, t in word])

    def moved(s):
        return {name[q]: name[plain.home.index(plain.place(q, m))]
                for q, m in (ex.where[k] for k in bits(s)) if m != p.sp.one}
    # BR DR and BL DL belong to different families: impossible with half turns, 6 turns with stops and not fewer
    one = play([('DB', 180), ('DR', 289.47), ('BL', 289.47), ('DB', 180), ('BL', 70.53), ('DR', 70.53)])
    assert moved(one) == {'DB DR': 'BL DB', 'BL DB': 'DB DR', 'BR DR': 'BL DL', 'BL DL': 'BR DR'}
    near = ball(ex, ex.start, 3)
    assert not any(near.get(s, 9) <= 2 for s in ball(ex, one, 3))
    # 7 turns with stops and not fewer, 8 half turns and not fewer
    two = play([('UR', 250.53), ('FR', 180), ('UR', 180), ('FR', 180), ('UR', 180), ('FR', 180), ('UR', 289.47)])
    assert moved(two) == {'FR UR': 'UB UR', 'UB UR': 'FR UR', 'DR FR': 'FR UF', 'FR UF': 'DR FR'}
    assert not set(near) & set(ball(ex, two, 3))
    assert two == play([(e, 180) for e in 'UF FR UR UF UR FR UF UR'.split()])
    a, b = ball(ex, ex.start, 4, True), ball(ex, two, 3, True)
    assert not set(a) & set(b)
    # the two families under half turns
    family = {n: n for n in name}

    def top(x):
        while family[x] != x:
            x = family[x]
        return x
    for s in ball(ex, ex.start, 1, True):
        for x, y in moved(s).items():
            family[top(x)] = top(y)
    assert top('BR DR') != top('BL DL')


def test_helicopter_counts():
    """All published shape counts for the Helicopter Cube, and the shorter list."""
    g = explore(helicopter_solid(), stops='home', keep_back=False)
    assert len(g.depth) == 654117
    assert count_up_to_symmetry(g) == (14098, 28055, {1: 13176, 2: 888, 4: 24, 6: 8, 12: 1, 48: 1})
    _, listed, branches = trim(g)
    assert (len(listed), len(branches)) == (253745, 126741)
    assert count_up_to_symmetry(g, listed)[:2] == (5547, 10997)
    short = explore(g.ex, allow=lambda ex, s: s in listed, keep_back=False)
    assert set(short.depth) == listed and all(short.depth[s] == g.depth[s] for s in listed)
    total, bad = missed_gaps(g)
    assert total == 1512 and not bad


if __name__ == '__main__':
    for name, f in list(globals().items()):
        if name.startswith('test_') and (name != 'test_helicopter_counts' or 'all' in sys.argv):
            f()
            print('ok', name, flush=True)
