"""Checks for lab/clearance_critical.py. Run: python -B lab/test_clearance_critical.py"""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from math import cos, hypot, sin
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from clearance_critical import (SLIDERS, betti, blocks_of, contact_complex, contacts, corner, face_error,
                                full_row, opening, row_values, sizes_along, touching, turning_rows)


def shape(blocks, room):
    numbers = betti(contact_complex(blocks, room))
    while numbers and numbers[-1] == 0:
        numbers.pop()
    return numbers


def fits(blocks, room):
    """Which sets of blocks fit in a row, for each axis. None if one fits exactly."""
    out = []
    for a in (0, 1):
        for k in range(1, len(blocks)+1):
            for s in combinations(range(len(blocks)), k):
                d = room[a]-sum(blocks[i][a] for i in s)
                if d == 0:
                    return None
                out.append(d > 0)
    return tuple(out)


def pieces_by_walking(blocks, room):
    """Number of components from single steps on the whole grid."""
    n = len(blocks)
    apart = lambda p, q, b, c: any(p[a]+b[a] <= q[a] or q[a]+c[a] <= p[a] for a in (0, 1))
    ok = lambda s: all(apart(s[i], s[j], blocks[i], blocks[j]) for i, j in combinations(range(n), 2))
    cells = [list(product(range(room[0]-b[0]+1), range(room[1]-b[1]+1))) for b in blocks]
    left, count = {s for s in product(*cells) if ok(s)}, 0
    while left:
        count += 1
        queue = deque([left.pop()])
        while queue:
            s = queue.popleft()
            for i in range(n):
                for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    t = s[:i]+((s[i][0]+dx, s[i][1]+dy),)+s[i+1:]
                    if t in left:
                        left.remove(t)
                        queue.append(t)
    return count


class Test(unittest.TestCase):
    def test_linear_test(self):
        rng, seen = random.Random(1), set()
        for _ in range(3000):  # opening() checks both kinds of answer itself
            n, m = rng.randint(1, 5), rng.randint(1, 8)
            seen.add(opening([[rng.randint(-2, 2) for _ in range(n)] for _ in range(m)])[0])
        self.assertEqual(seen, {"opens", "jammed"})

    def test_two_corners(self):
        """A square between two blocks that meet it at opposite corners. Moving right and down
        leaves both blocks, yet the passage opens exactly here, and the full test says so."""
        below, above = [(1, 0), (0, 1)], [(-1, 0), (0, -1)]
        v = (1, -1)
        widens = lambda faces: max(a*v[0]+b*v[1] for a, b in faces)
        self.assertTrue(widens(below) > 0 and widens(above) > 0)
        self.assertEqual(opening(below+above)[0], "jammed")

    def test_known_shapes(self):
        unit = [(1, 1)]*3
        self.assertEqual(shape(unit, (6, 6)), [1, 3, 2])      # three points in the plane
        self.assertEqual(shape(unit, (2, 2)), [2, 2])         # the 2 by 2 sliding puzzle
        self.assertEqual(shape(unit[:2], (2, 2)), [1, 1])
        self.assertEqual(shape(unit[:2], (2, 1)), [2])

    def test_shape_changes_only_at_rows(self):
        rng, changed = random.Random(2), 0
        for _ in range(25):
            size = [(rng.randint(1, 3), rng.randint(1, 3)) for _ in range(3)]
            room = (rng.randint(3, 5), rng.randint(3, 5))
            values = {F(0)}
            for a in (0, 1):
                values |= {g for g in row_values([s[a] for s in size], room[a], 1)}
            values = sorted(g for g in values if 0 <= g < 1)+[F(1)]
            at = lambda g: shape([(x-g, y-g) for x, y in size], room)
            last = None
            for low, high in zip(values, values[1:]):
                here = at(low)
                for t in (F(1, 50), F(1, 2), F(49, 50)):
                    self.assertEqual(at(low+t*(high-low)), here)
                changed += last is not None and here != last
                last = here
        self.assertGreater(changed, 5)

    def test_same_rows_same_shape(self):
        rng, seen, pairs = random.Random(3), {}, 0
        for _ in range(700):
            blocks = [(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(3)]
            room = (10, 10)
            key = fits(blocks, room)
            if key is None:
                continue
            if key in seen:
                pairs += 1
                if pairs <= 150:
                    self.assertEqual(shape(blocks, room), seen[key])
            else:
                seen[key] = shape(blocks, room)
        self.assertGreater(pairs, 100)

    def test_components(self):
        rng = random.Random(4)
        for _ in range(40):
            blocks = [(rng.randint(1, 2), rng.randint(1, 3)) for _ in range(3)]
            room = (rng.randint(3, 4), rng.randint(3, 4))
            b = shape(blocks, room)
            self.assertEqual(b[0] if b else 0, pieces_by_walking(blocks, room))

    def test_sliders(self):
        pitch = 18
        first = min(g for a in "xy" for g in row_values(sizes_along(SLIDERS, a), 6, pitch) if g > 0)
        self.assertEqual(first, F(18, 7))
        self.assertEqual(min(face_error(sizes_along(SLIDERS, a), 6, pitch, F(1, 2)) for a in "xy"), F(1, 6))
        gap, blocks, places = full_row(pitch)
        self.assertEqual(gap, first)
        hit = contacts(blocks, 6*pitch, places)
        self.assertEqual(opening([r for r, _ in hit])[0], "jammed")

    def test_sliders_positions_open(self):
        """Pack the printed bars tightly in random ways. Every position must open."""
        rng, most = random.Random(5), 0
        start = [1, 1, 0, 2, 0, 3, 0, 4, 0, 0, 4]
        for gap in (F(1, 2), F(1), F(5, 2)):
            blocks = blocks_of(SLIDERS, 18, gap)
            for _ in range(6):
                at = []
                for (d, lane, _), s, b in zip(SLIDERS["bars"], start, blocks):
                    at.append([F(18*(s if d == "x" else lane)), F(18*(lane if d == "x" else s))])
                for _ in range(60):  # push a bar until it touches something
                    i, a, e = rng.randrange(11), rng.randrange(2), rng.choice((-1, 1))
                    room = at[i][a] if e < 0 else 108-at[i][a]-blocks[i][a]
                    for j in range(11):
                        o = 1-a
                        if j != i and at[i][o] < at[j][o]+blocks[j][o] and at[j][o] < at[i][o]+blocks[i][o]:
                            d = at[i][a]-at[j][a]-blocks[j][a] if e < 0 else at[j][a]-at[i][a]-blocks[i][a]
                            if d >= 0:
                                room = min(room, d)
                    at[i][a] += e*room
                hit = contacts(blocks, 108, at)
                most = max(most, len(hit))
                self.assertEqual(opening([r for r, _ in hit])[0], "opens")
        self.assertGreater(most, 12)

    def test_corner(self):
        for half in (F(1, 10), F(1, 4), F(2, 5)):
            self.assertEqual(opening(turning_rows(*corner(half)))[0], "jammed")
            self.assertEqual(opening(turning_rows(*corner(half, F(1, 100))))[0], "opens")
            self.assertIsNone(turning_rows(*corner(half, F(-1, 100))))

    def test_turning_growth(self):
        """Where the test opens a contact, the signed distance grows from every nearby pose."""
        rng = random.Random(6)

        def polygon():
            while True:
                pts = sorted({(F(rng.randint(-6, 6)), F(rng.randint(-6, 6))) for _ in range(6)})
                hull = []
                for part in (pts, pts[::-1]):
                    side = []
                    for z in part:
                        while len(side) > 1 and ((side[-1][0]-side[-2][0])*(z[1]-side[-2][1])
                                                 - (side[-1][1]-side[-2][1])*(z[0]-side[-2][0])) <= 0:
                            side.pop()
                        side.append(z)
                    hull += side[:-1]
                if len(hull) > 2:
                    return hull

        def distance(p, q):
            best = -1e9
            for a, b in list(zip(p, p[1:]+p[:1])):
                n = (b[1]-a[1], a[0]-b[0])
                best = max(best, (min(n[0]*z[0]+n[1]*z[1] for z in q)-n[0]*a[0]-n[1]*a[1])/hypot(*n))
            for a, b in list(zip(q, q[1:]+q[:1])):
                n = (b[1]-a[1], a[0]-b[0])
                best = max(best, (min(n[0]*z[0]+n[1]*z[1] for z in p)-n[0]*a[0]-n[1]*a[1])/hypot(*n))
            if best <= 0:
                return best
            far = 1e9
            for u, w in ((p, q), (q, p)):
                for z in u:
                    for a, b in zip(w, w[1:]+w[:1]):
                        d = (b[0]-a[0], b[1]-a[1])
                        t = max(0, min(1, ((z[0]-a[0])*d[0]+(z[1]-a[1])*d[1])/(d[0]**2+d[1]**2)))
                        far = min(far, hypot(z[0]-a[0]-t*d[0], z[1]-a[1]-t*d[1]))
            return far

        def moved(poly, x, y, w):
            return [(x+cos(w)*a-sin(w)*b, y+sin(w)*a+cos(w)*b) for a, b in map(lambda z: (float(z[0]), float(z[1])), poly)]

        tested = kinds = 0
        for _ in range(400):
            p, q = polygon(), polygon()
            # Put a corner or a side of q against a corner or a side of p.
            n = rng.choice([(b[1]-a[1], a[0]-b[0]) for a, b in zip(p, p[1:]+p[:1])]+[(1, 2), (-1, 1)])
            level = max(n[0]*z[0]+n[1]*z[1] for z in p)
            top = [z for z in p if n[0]*z[0]+n[1]*z[1] == level]
            t = F(rng.randint(0, 4), 4)
            top = [t*a+(1-t)*b for a, b in zip(top[0], top[-1])]  # a corner or a point of a side
            low = min(q, key=lambda z: n[0]*z[0]+n[1]*z[1])
            q = [(z[0]+top[0]-low[0], z[1]+top[1]-low[1]) for z in q]
            normals, ends = touching(p, q)
            self.assertTrue(normals and ends)
            # Random relative speeds: keep those that pass the test with room to spare.
            rows = [[float(x) for x in r] for r in turning_rows([[p], [q]])]
            for _ in range(40):
                v = [rng.uniform(-1, 1) for _ in range(6)]
                v[2] *= .3
                v[5] *= .3
                worst = min(sum(a*b for a, b in zip(r, v))/hypot(r[0], r[1]) for r in rows)
                if worst < .05:
                    continue
                tested += 1
                kinds |= 1 << len(ends) | 8 << len(normals)
                pose = [rng.uniform(-1e-5, 1e-5) for _ in range(6)]
                before = distance(moved(p, *pose[:3]), moved(q, *pose[3:]))
                for t in (1e-6, 1e-5, 1e-4):
                    now = [a+t*b for a, b in zip(pose, v)]
                    after = distance(moved(p, *now[:3]), moved(q, *now[3:]))
                    self.assertGreater(after-before, .3*worst*t)
        self.assertGreater(tested, 1000)
        self.assertEqual(kinds & 54, 54)  # corner and side contacts, one normal and two


if __name__ == "__main__":
    unittest.main()
