"""Geometry, timed strokes and winding checks for research/tracks/gear_map.md."""
from itertools import product
from math import cos, hypot, pi, sin, sqrt
import unittest


def variation(path):
    return sum(abs(x-y) for x, y in zip(path, path[1:]))


def views(path):
    """Original and expanding-window maximum on eight half steps, scaled by 4."""
    raw = [2*(a+b) for a, b in zip(path, path[1:])]
    original = tuple(4*path[j//2] if j % 2 == 0 else raw[j//2] for j in range(9))
    maximum = tuple(4*max(path[max(0, j-4):min(4, j)+1]) for j in range(9))
    return original, maximum


def chord_program(steps, count, first):
    """Test equal lengths and turn sides independently on a regular point grid."""
    z = [complex(cos(2*pi*j/count), sin(2*pi*j/count)) for j in range(count)]
    length = abs(z[first] - z[0])
    side = z[first].imag
    p = first
    for _ in range(steps-1):
        options = [
            j for j in range(count)
            if abs(abs(z[j]-z[p]) - length) < 1e-9
            and (z[p].conjugate()*z[j]).imag * side >= -1e-9
        ]
        if len(options) != 1:
            raise AssertionError((p, first, options))
        p = options[0]
    return p


def cylinder(m):
    """Triangulate the ruled surface by joining the rim to its measured dial marks."""
    n = max(5, 5*abs(m))
    dial = [(1 if m >= 0 else -1)*chord_program(abs(m), n, j) % n
            if m else 0 for j in range(n)]
    scale = max(1, abs(m))
    assert all(x % scale == 0 for x in dial)
    rim = list(range(5, 5+n))
    core = [x//scale for x in dial]
    edges = {(i, (i+1) % 5) for i in range(5)}
    triangles = []
    loop = []
    for i in range(n):
        a, b = rim[i-1], rim[i]
        c, d = core[i-1], core[i]
        loop.append((a, b))
        triangles.append((a, b, d))
        if c != d:
            triangles.append((a, d, c))
    for a, b, c in triangles:
        edges.update(((a, b), (b, c), (c, a)))
    ids = {e: i for i, e in enumerate(sorted({tuple(sorted(e)) for e in edges}))}

    def boundary(pairs):
        return {ids[min(a, b), max(a, b)]: 1 if a < b else -1 for a, b in pairs}

    columns = [boundary([(a, b), (b, c), (c, a)]) for a, b, c in triangles]
    return n + 5, len(ids), columns, boundary(loop)


def rank(columns, field):
    pivots = {}
    for col in columns:
        v = {i: x % field for i, x in col.items() if x % field}
        while v:
            i = max(v)
            if i not in pivots:
                inv = pow(v[i], -1, field)
                pivots[i] = {j: x*inv % field for j, x in v.items()}
                break
            factor = v[i]
            for j, x in pivots[i].items():
                value = (v.get(j, 0) - factor*x) % field
                if value:
                    v[j] = value
                else:
                    v.pop(j, None)
    return len(pivots)


def sampled_angles(r, n, square, windows=2):
    """Sample the raw ruler comparisons on a periodic n by 2n angular grid."""
    kept = set()
    pairs = []
    for i in range(n):
        points = []
        for k in range(windows):
            t = pi*k/windows
            u = 2*pi*i/n - t
            points.append((20*cos(t), 20*sin(t), 20*cos(u), 20*sin(u)))
        pairs.append(points)
    for i, j in product(range(n), range(2*n)):
        x, y = r*cos(pi*j/n), r*sin(pi*j/n)
        errors = [abs((x-a)**2+(y-b)**2 - ((x-u)**2+(y-v)**2))
                  for a, b, u, v in pairs[i]]
        reading = max(errors) if square else hypot(*errors)
        if reading <= 320+1e-8:
            kept.add((i, j))
    edges = faces = 0
    for i, j in kept:
        u, v = (i+1) % n, (j+1) % (2*n)
        east, north = (u, j) in kept, (i, v) in kept
        edges += east + north
        faces += east and north and (u, v) in kept
    remaining = kept.copy()
    todo = [remaining.pop()]
    while todo:
        i, j = todo.pop()
        for u, v in ((i+1, j), (i-1, j), (i, j+1), (i, j-1)):
            q = u % n, v % (2*n)
            if q in remaining:
                remaining.remove(q)
                todo.append(q)
    assert not remaining
    # A proper subcomplex of this cellulated torus has no 2-cycle.
    return (len(kept), edges, faces), 1 + int(faces == 2*n*n) - len(kept)+edges-faces


class GearMapTests(unittest.TestCase):
    def test_many_windows(self):
        for k in range(2, 11):
            opening = 4/cos(pi/(2*k))
            counts, rank = sampled_angles(opening, 8*k, True, k)
            self.assertEqual(rank, 2*k+1)
            if k == 10:
                self.assertEqual(counts, (11900, 23440, 11520))

    def test_square_vs_round_windows(self):
        for n in (16, 32, 64):
            for r, expected in ((8, 1), (6, 1), (4*sqrt(2), 5), (5, 5), (4.5, 5), (4, 2)):
                self.assertEqual(sampled_angles(r, n, True)[1], expected)
                self.assertEqual(sampled_angles(r, n, False)[1], 1 if r > 4 else 2)
        self.assertEqual(sampled_angles(5, 32, True)[0], (1500, 2872, 1368))

    def test_four_named_arms(self):
        # Half-angle direction (a,b) gives rational full-angle coordinates.
        for a, b in product(range(-4, 5), repeat=2):
            d = a*a + b*b
            if not d:
                continue
            c, s = a*a-b*b, 2*a*b
            for x, y in product(range(-8, 9), repeat=2):
                if x*x+y*y > 64:
                    continue

                def squared(u, v):
                    return (d*x-20*u)**2 + (d*y-20*v)**2

                da = squared(d, 0) - squared(c, s)
                db = squared(0, d) - squared(s, -c)
                self.assertEqual(da*da+db*db, 80**2 * d**3 * (a*y-b*x)**2)

    def test_closed_loop_threshold(self):
        # Sample actual arm lengths along a once-around dial with a fixed east peg.
        for r in (5, 6, 7, 8):
            worst = 0
            for i in range(121):
                angle = 2*pi*i/120
                a, b = 20*cos(angle), 20*sin(angle)
                da = (r-20)**2 - ((r-a)**2 + b*b)
                db = r*r + 400 - ((r-b)**2 + a*a)
                worst = max(worst, (da*da+db*db)**0.5/80)
            self.assertAlmostEqual(worst, r)
            self.assertEqual(worst <= 6+1e-10, r <= 6)
            self.assertEqual(r*r + (6+2)**2 >= 100, r >= 6)

    def test_unmarked_peaks(self):
        s_paths = [views((0, *u, 0)) for u in product(range(6), repeat=3) if 5 in u]
        h_paths = [views((0, *v, 0)) for v in product(range(5), repeat=3)]
        tent = tuple(min(i, 8-i) for i in range(9))
        for q in (0, 2, 4):
            for (s, ds), (h, dh) in product(s_paths, h_paths):
                if any(a-b > 4*(5-q) for a, b in zip(s, h)):
                    continue
                score = variation(s) + variation(h)
                for a, b in ((ds, dh), (tuple(5*t for t in tent), tuple(q*t for t in tent))):
                    self.assertEqual(a[4], 20)
                    self.assertTrue(all(u-v <= 4*(5-q) for u, v in zip(a, b)))
                    self.assertLessEqual(variation(a)+variation(b), score)
                self.assertTrue(all(x <= y for x, y in zip(s, ds)))
                self.assertTrue(all(x <= y for x, y in zip(h, dh)))

    def test_signed_chords(self):
        for n in (7, 8, 23):
            for m in range(1, 10):
                for j in range(n):
                    self.assertEqual(chord_program(m, n, j), m*j % n)

    def test_rim_inclusion(self):
        for m in range(-7, 8):
            n = 5 * max(1, abs(m))
            samples = [(1 if m > 0 else -1)*chord_program(abs(m), n, i)
                       if m else 0 for i in range(n)]
            turn = sum((samples[i]-samples[i-1]+n//2) % n - n//2 for i in range(n))
            self.assertEqual(turn, n*m)
            v, e, faces, rim = cylinder(m)
            for p in (2, 3, 5, 7):
                r = rank(faces, p)
                self.assertEqual(e-v+1-r, 1)
                self.assertEqual(rank(faces+[rim], p)-r, int(m % p != 0))


if __name__ == "__main__":
    unittest.main()
