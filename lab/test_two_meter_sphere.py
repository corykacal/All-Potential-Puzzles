"""Exact two-meter gate and piecewise linear deformations. See two_meter_sphere.md."""
from fractions import Fraction as F
from itertools import combinations, pairwise
import unittest


def mix(p, q, u):
    return tuple(a+(b-a)*u for a, b in zip(p, q))


def breaks(a, b, levels):
    for x in levels:
        if min(a, b) < x < max(a, b):
            yield F(x-a, b-a)


def cut(path, axis, levels):
    yield path[0]
    for p, q in pairwise(path):
        for t in sorted(set(breaks(p[axis], q[axis], levels))):
            yield mix(p, q, t)
        yield q


def bill(path):
    return tuple(sum(abs(p[i]-q[i]) for p, q in pairwise(path)) for i in (0, 1))


def gain(y):
    return max(0, y-1)


def shape(i, z):
    return max(0, min(1, F(3, 2)-abs(z-(4*i+2))))


def trim(weights):
    scales = [gain(x) for x in weights]
    return tuple(F(x, sum(scales)) for x in scales)


class Maze:
    def __init__(self, n):
        self.n, self.h, self.m = n, n+1, 3*(n+1)
        self.heights = [F(j, 2) for j in range(8*n+1)]

    def limits(self, c, b):
        return 2*(self.n*self.m-c), 2*b

    def slacks(self):
        # Each tuple (a,b,c,d) imposes a*x+b*y+c*z+d >= 0.
        def box(lo, hi, bottom, top, start, stop):
            return ((1, 0, 0, -lo), (-1, 0, 0, hi), (0, 1, 0, -bottom),
                    (0, -1, 0, top), (0, 0, 1, -start), (0, 0, -1, stop))
        r = F(1, 2)
        for i in range(self.n+1):
            z = 4*i
            yield box(-1, 0, -1, 0, max(0, z-r), min(4*self.n, z+r))
            if i < self.n:
                for j in (0, 2):
                    yield box(-1, self.m+1, -1, self.h, z+j+r, z+j+1+r)
                yield box(self.m, self.m+1, 0, 1, z+1+r, z+2+r)
                yield box(0, self.m+1, 1, self.h, z+1+r, z+2+r)+((1, 1, 0, -self.m-1),)

    def legal(self, path):
        # Clip each segment against all convex cells and merge their intervals.
        if path[0] != (0, 0, 0) or path[-1] != (0, 0, 4*self.n):
            return False
        cells = list(self.slacks())
        for p, q in pairwise(path):
            intervals = []
            for cell in cells:
                lo, hi = 0, 1
                for a, b, c, d in reversed(cell):
                    x = a*p[0]+b*p[1]+c*p[2]+d
                    y = a*q[0]+b*q[1]+c*q[2]+d
                    if max(x, y) < 0:
                        break
                    if x < 0:
                        lo = max(lo, F(-x, y-x))
                    if y < 0:
                        hi = min(hi, F(x, x-y))
                else:
                    if lo <= hi:
                        intervals.append((lo, hi))
            end = 0
            for lo, hi in sorted(intervals):
                if lo > end:
                    return False
                end = max(end, hi)
            if end < 1:
                return False
        return True

    def witness(self, weights, z):
        w = [shape(i, z) for i in range(self.n)]
        return (sum((self.m-gain(y))*t for y, t in zip(weights, w)),
                sum(y*t for y, t in zip(weights, w)), z)

    def canonical(self, weights):
        return [self.witness(weights, z) for z in self.heights]

    def deformations(self, path):
        """Yield paired polylines on a common subdivision at each operation."""
        path = list(cut(list(cut(path, 0, (0,))), 1, (0,)))
        clamped = [(max(0, x), max(0, y), z) for x, y, z in path]
        yield path, clamped
        path = list(cut(clamped, 2, range(0, 4*self.n+1, 4)))
        xs = [[x if 4*i <= z <= 4*i+4 else 0 for x, y, z in path]
              for i in range(self.n)]
        peaks = [max(row) for row in xs]
        u = [max(y for x, y, z in path if 4*i <= z <= 4*i+4)
             for i in range(self.n)]
        left, top = self.h+1, 2*self.h
        before, tall, low = [], [], []
        for j, (p, q) in enumerate(pairwise(path)):
            # The smaller running maximum on this segment is max(floor,x(t)).
            floors = [min(max(row[:j+1]), max(row[j+1:])) for row in xs]
            cuts = {0, 1}
            for row, floor in zip(xs, floors):
                cuts.update(breaks(row[j], row[j+1], (floor, left, top)))
            for t in sorted(cuts):
                point = mix(p, q, t)
                masks = []
                for row, floor in zip(xs, floors):
                    x = row[j]+t*(row[j+1]-row[j])
                    masks.append(max(0, min(1, F(max(floor, x)-left, top-left))))
                y = sum(v*r for v, r in zip(u, masks))
                before.append(point)
                tall.append((sum(x*r for x, r in zip(peaks, masks)), y, point[2]))
                low.append((sum((self.m-gain(v))*r for v, r in zip(u, masks)), y, point[2]))
        yield before, tall
        yield tall, low
        before, after, furthest = [], [], 0
        for p, q in pairwise(low):
            for t in (0, *breaks(p[2], q[2], (furthest,)), 1):
                x, y, z = mix(p, q, t)
                before.append((x, y, z))
                furthest = max(furthest, z)
                after.append((x, y, furthest))
        yield before, after
        before = list(cut(after, 2, self.heights))
        yield before, [self.witness(u, z) for x, y, z in before]


class TwoMeters(unittest.TestCase):
    def test_box_cutoff(self):
        # At (0,0,2) both adjacent rooms cover the whole horizontal slice.
        # Only they can cover its lower left corner within this height range.
        for r in (F(1, 10), F(49, 100), F(1, 2), F(3, 4)):
            end = 2-r
            for a, b in ((F(1, 2), F(3, 2)), (F(5, 2), F(7, 2))):
                if a-r <= end:
                    end = max(end, b+r)
            self.assertEqual(end >= 2+r, r >= F(1, 2))
            if r < F(1, 2):
                for i in range(-49, 50):
                    z = 2+F(i, 100)
                    w = min(z+r, max(z-r, 2))
                    self.assertLess(abs(w-2)+r, F(1, 2))

    def test_all_faces(self):
        room = Maze(5)
        self.assertEqual(len(list(room.slacks())), 26)
        for k in range(1, 6):
            for face in combinations(range(5), k):
                weights = tuple(F(6, k) if i in face else 0 for i in range(5))
                path = room.canonical(weights)
                self.assertTrue(room.legal(path))
                self.assertEqual(bill(path), room.limits(6-k, 6))
                self.assertEqual(bill(path)[0] <= 176, k < 5)
        self.assertFalse(room.legal([(0, 0, 0), (0, 0, 20)]))

    def test_backtracking(self):
        room = Maze(2)
        # Negative positions, an unused return through the reset, separate
        # x,y peaks, a peak retraversal and a false start into the next room.
        path = [(0, 0, 0), (F(-1, 4), 0, F(1, 2)), (0, 0, 1),
                (F(1, 4), 0, 1), (0, 0, 1), (0, 0, 0), (0, 0, 1),
                (6, 3, 1), (7, 3, F(3, 2)), (7, 3, 2), (F(29, 4), 3, 3), (7, 3, 2),
                (7, 3, 3), (0, 0, 3), (0, 0, 5), (0, 0, 4),
                (0, 0, 5), (9, 0, 5), (9, 0, 7), (0, 0, 7), (0, 0, 8)]
        self.assertTrue(room.legal(path))
        self.assertEqual(bill(path), room.limits(F(5, 4), 3))
        last = bill(path)
        for a, b in room.deformations(path):
            self.assertEqual(bill(a), last)
            for t in (F(1, 3), F(2, 3), 1):
                p = [mix(x, y, t) for x, y in zip(a, b, strict=True)]
                self.assertTrue(room.legal(p))
                self.assertTrue(all(x <= y for x, y in zip(bill(p), last)))
            last = bill(b)
        self.assertEqual(last, room.limits(2, 3))

    def test_trim(self):
        # Nonintegral simultaneous changes of both budgets.
        b, c = F(23, 4), F(3, 2)
        u = (2, F(5, 2), F(1, 2), F(1, 4), 0)
        target = tuple(b*x for x in trim(u))
        for j in range(17):
            w = mix(u, target, F(j, 16))
            self.assertLessEqual(sum(w), b)
            self.assertGreaterEqual(sum(map(gain, w)), c)
        self.assertLessEqual(sum(x > 0 for x in target), b-c)


if __name__ == '__main__':
    unittest.main()
