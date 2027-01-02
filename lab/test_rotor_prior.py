"""Independent exact checks of constant-width savings in research/travel/rotor_prior.md."""

from fractions import Fraction as F
from itertools import pairwise, product
import unittest

if __package__:
    from .test_universal_compile import make_board
else:
    from test_universal_compile import make_board


def family(dial):
    """Four rational points on a quarter circle sent through p_lambda."""
    def p(x):
        return (1-dial) * x**3 + dial * x**5

    return [(p(F(x, 5)), p(F(y, 5))) for x, y in
            [(5, 0), (4, 3), (3, 4), (0, 5)]]


def rows(columns):
    ys = [1] + [y for _, y in columns] + [1]
    return [min(a, b) for a, b in pairwise(ys)]


def replay(columns, angles, tuned):
    """Apply the two signed shifts on every shaft and sample the room turns."""
    n = len(columns) + 1
    assert n % 4 == 0
    j = n // 4
    edges = [(i, i+1, (1, i % 2, 0)) for i in range(j)]
    a = F(1, 100 * (2*j+2))
    r, h, eps = a/4, a/5, a/1000
    assert 226*eps < r
    board = make_board(j+1, edges, 0, tune=(r, r, h) if tuned else (0, 0, 0))
    start, end = board.centers
    caps = [(0, 1), *columns, (0, 1)]
    shifts = []
    rooms = [("station", 0)]
    shafts = [("tip", 0)]
    levels = [start[2], -h]

    def sign(k):
        return 1 if k % 2 else -1

    for i, t in enumerate(rows(columns), start=1):
        label = divmod(i-1, 4)
        left, right, (b, c), height = board.rows[label]
        rooms += [("row", label), ("station", right)]
        levels += [height+h, -h]
        y = b+r-eps*t if sign(i) > 0 else c-r+eps*t
        for k, station in ((i-1, left), (i, right)):
            shafts.append(("shaft", label, station))
            (lo, hi) = board.boxes[shafts[-1]][0]
            u, v = caps[k]
            if k in (0, n):
                x = start[0] if k == 0 else end[0]
            else:
                x = lo+r-eps*u if sign(k) > 0 else hi-r+eps*u
            shifts.append((x, y, sign(k)*u, sign(i)*v))

    levels.append(end[2])
    shafts.append(("tip", j))
    shifts.insert(0, (*start[:2], *shifts[0][2:]))
    shifts.append((*end[:2], *shifts[-1][2:]))
    samples = [(sx*x, sy*y) for (x, y), sx, sy in product(angles, [-1, 1], [-1, 1])]

    def fits(key, x, y, u, v):
        for (lo, hi), center in zip(board.boxes[key][:2], (x+u*eps, y+v*eps)):
            assert lo+r <= center <= hi-r

    for key, pose in zip(shafts, shifts):
        fits(key, *pose)
    for tip, pose in ((shafts[0], start), (shafts[-1], end)):
        for u, v in samples:
            fits(tip, *pose[:2], u, v)
    for k, (key, (p, q)) in enumerate(zip(rooms, pairwise(shifts))):
        fits(key, *p)
        fits(key, *q)
        dim = k % 2
        assert p[dim] == q[dim]
        if not k or k == 2*n:
            continue
        sense = sign((k+1)//2)
        gain = min(p[dim+2]*sense, q[dim+2]*sense)
        for shift in samples:
            if shift[dim]*sense >= gain:
                fits(key, (p[0]+q[0])/2, (p[1]+q[1])/2, *shift)

    def variation(sequence):
        return sum(abs(a-b) for a, b in pairwise(sequence))

    actual = [variation(p[axis] for p in shifts) for axis in (0, 1)] + [variation(levels)]
    nominal = [c + 2*sum(w[k] for _, _, w in edges) for k, c in enumerate(board.costs)]
    if not tuned:
        nominal[0] += (8*j-2)*r
        nominal[1] += 8*j*r
        nominal[2] += (16*j+2)*h
    return tuple((b-a)/(2*eps) for a, b in zip(actual, nominal))


CROSS = [(1, 0), (F(1, 2), 0), (0, 0), (0, F(1, 2)), (0, 1)]


class RotorPrior(unittest.TestCase):
    def test_motion(self):
        for grid in (family(0), family(F(1, 2)), family(1), CROSS):
            for n in (4, 8):
                choices = [p for p in grid if p[0] or p[1] == 1]
                columns = sorted([choices[k % len(choices)] for k in range(n-1)], reverse=True)
                for tuned in (False, True):
                    self.assertEqual(replay(columns, grid, tuned),
                                     (sum(x for x, _ in columns), sum(rows(columns)), 0))

    def test_sorting(self):
        for grid in (family(0), family(F(1, 2)), family(1)):
            best = {}
            for ids in product(range(len(grid)), repeat=7):
                key = tuple(sorted(ids))
                value = sum(rows([grid[i] for i in ids]))
                best[key] = max(best.get(key, 0), value)
            for ids, score in best.items():
                ys = [grid[i][1] for i in ids]
                self.assertEqual(score, min(ys) + sum(ys))

    def test_staircase(self):
        for n in (4, 8, 12):
            best = [0] * n
            for columns in product((CROSS[0], CROSS[-1]), repeat=n-1):
                count = sum(x for x, _ in columns)
                best[count] = max(best[count], sum(rows(columns)))
            self.assertEqual(best, [n, *range(n-2, -1, -1)])

    def test_challenge(self):
        grid = family(0)
        s, t, z = replay([grid[0], grid[1], grid[-1]], grid, True)
        self.assertEqual((s, t, z), (1+F(64, 125), 1+F(27, 125), 0))
        self.assertGreater(s, F(3, 2))
        self.assertGreater(t, F(9, 8))
        # f5(1/2)<1/32 and f5(1/4)<1/4 via powers with rational bounds.
        self.assertGreater(F(1, 2)**2, F(3, 4)**5)
        self.assertGreater(F(1, 4)**2, F(1, 2)**5)
        upper = {0: 1, F(1, 4): F(1, 4), F(1, 2): F(1, 32), F(3, 4): F(1, 32), 1: 0}
        for i, j, k in ((1, F(1, 2), 0), (1, F(1, 4), F(1, 4)),
                        (F(3, 4), F(3, 4), 0), (F(1, 2),)*3):
            self.assertEqual(i+j+k, F(3, 2))
            self.assertLess(2*upper[i]+upper[j]+upper[k], F(9, 8))


if __name__ == "__main__":
    unittest.main()
