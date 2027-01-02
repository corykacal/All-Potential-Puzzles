"""Construct the stable projection solid and check research/spaces/stable_diagrams.md."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, pairwise, product
import unittest

if __package__:
    from .filtration import chains, compile_board, parse, square, turns
else:
    from filtration import chains, compile_board, parse, square, turns


@dataclass(frozen=True)
class Cell:
    """One closed rational polytope, defined by affine slacks >= 0."""
    m: int
    z0: int
    base: int
    slope: int
    half: int
    ramp: int = 0       # -1 entrance, 1 exit, 2 final exit
    gain: F = F(0)
    branch: int = 0     # +4n for linear, -4n for saturated

    def slacks(self, point):
        x, y, z = point
        t = z-self.z0
        y -= self.base+self.slope*t
        common = (t-self.half, self.half+1-t)
        if self.ramp:
            k = F(2-t, 2) if self.ramp < 0 else F(t, 2) if self.ramp == 1 else 0
            hi = 0 if self.half == int(self.ramp > 0) else self.m
            return common+(x+1, hi-x, y-k+1, k-y)
        d = t if self.half == 0 else 2-t
        u = self.m-x
        f = self.gain
        if self.branch > 0:
            common += (1-self.branch*u,)
            f *= self.branch*u
        elif self.branch < 0:
            common += (-self.branch*u-1,)
        return common+(u, 1-u, y+1, y-f+2*(1-d), 2*d-y)

    def clip(self, p, q):
        z = self.z0+self.half
        if max(p[2], q[2]) < z or min(p[2], q[2]) > z+1:
            return None
        lo, hi = 0, 1
        for a, b in zip(self.slacks(p), self.slacks(q)):
            if max(a, b) < 0:
                return None
            if a < 0:
                lo = max(lo, F(-a, b-a))
            if b < 0:
                hi = min(hi, F(a, a-b))
        return (lo, hi) if lo <= hi else None


class Stable:
    def __init__(self, rows):
        self.rows = tuple(tuple(map(F, row)) for row in rows)
        self.n = n = len(self.rows[0])
        if not n or any(len(r) != n or min(r) < 0 or max(r) > 1 for r in self.rows):
            raise ValueError('Expected equally long rows with gains in [0,1]')
        self.m = 3*n+3
        self.slopes = tuple(3*(i+1) for i in range(len(rows)))
        self.last = self.slopes[-1]+3
        self.height = 4+2*len(rows)
        self.rise = 2*(1+self.last+sum(self.slopes))
        self.offsets = tuple(2*n*(self.last-1+sum(abs(t-s) for t in self.slopes))
                             for s in self.slopes)

    def cells(self):
        for i in range(self.n):
            y, z = self.rise*i, self.height*i
            for h in (0, 1):
                yield Cell(self.m, z, y, 1, h, -1)
            y, z = y+2, z+2
            for s, row in zip(self.slopes, self.rows):
                for h in (0, 1):
                    for b in ((4*self.n, -4*self.n) if row[i] else (0,)):
                        yield Cell(self.m, z, y, s, h, gain=row[i], branch=b)
                y, z = y+2*s, z+2
            for h in (0, 1):
                yield Cell(self.m, z, y, self.last, h, 1+int(i+1 == self.n))

    def contains(self, path):
        cells = list(self.cells())
        for p, q in pairwise(path):
            end = 0
            sections = (cell.clip(p, q) for cell in cells)
            for left, right in sorted(pair for pair in sections if pair is not None):
                if left > end:
                    break
                end = max(end, right)
            if end < 1:
                return False
        return True

    def canonical(self, u, clearance=0):
        if len(u) != self.n or min(u) < 0 or max(u) > 1:
            raise ValueError('Expected one setting per stage')
        e = F(clearance)
        if not 0 <= e < F(1, 2):
            raise ValueError('Use a small perturbation in [0,1/2)')
        path = [(0, 0, 0)]
        for i, a in enumerate(map(F, u)):
            a = e+(1-2*e)*a
            x = self.m-a
            y, z = i*self.rise, i*self.height
            path.extend(((-e, y+1, z+1), (x, y+2-e, z+2)))
            y, z = y+2, z+2
            for s, row in zip(self.slopes, self.rows):
                f = row[i]*min(1, 4*self.n*a)
                path.extend(((x, y+s+f+e, z+1), (x, y+2*s-e, z+2)))
                y, z = y+2*s, z+2
            last = i+1 == self.n
            path.extend(((-e, y+self.last-(e if last else 0), z+1),
                         (0 if last else -e, y+2*self.last+(0 if last else e), z+2)))
        return path

    def bill(self, path):
        deltas = [(a-x, b-y, c-z) for (x, y, z), (a, b, c) in pairwise(path)]
        return (sum(abs(x) for x, _, _ in deltas),)+tuple(
            sum(abs(y-s*z) for _, y, z in deltas) for s in self.slopes)

    def caps(self, c, b):
        return (2*(self.n*self.m-c),)+tuple(
            k+2*v for k, v in zip(self.offsets, b, strict=True))


def graded(data):
    levels, _ = parse(data, allow_empty=True)
    if any(levels.values()):
        order = compile_board(data)
        grades = [v['grade'] for v in order['controls']]
        n = len(grades)
        pairs = set(order['allowed_pairs'])
        best = []
        for j in range(n):
            previous = (best[i] for i in range(j) if (i, j) in pairs)
            best.append(max(previous, key=len, default=())+(j,))
        longest = max(best, key=len)
        h = len(longest)
        fixed = [tuple(1 if i == j else 0 if (min(i, j), max(i, j)) in pairs
                       else F(1, h) for i in range(n))
                 for j in range(n) if j not in longest]
        controls = [1+F(1, 2*h)]*len(fixed)
    else:
        grades, n, h = [], 1, 1
        fixed, controls = [(1,)], [F(1, 2)]
    scale = []
    for column in zip(*levels):
        values = sorted(set(column))
        scale.append({v: F(1, (h+1)**(len(values)-1-k)) for k, v in enumerate(values)})
    adjustable = [tuple(a[g[j]] for g in grades) or (0,) for j, a in enumerate(scale)]
    model = Stable(fixed+adjustable)
    limits = {g: model.caps(F(1, 2), controls+[
        (h+F(1, 2))*a[v] for a, v in zip(scale, g)]) for g in levels}
    return model, limits, h


def sliding_max(path, width):
    """Exact piecewise linear y,z maxima with an integer trailing window."""
    out = []
    for j, (p, q) in enumerate(pairwise(path)):
        a, b = max(0, j-width), max(0, j+1-width)
        cuts = {F(0), F(1)}
        lines = {}
        for axis in (1, 2):
            mid = max(v[axis] for v in path[b:j+1])
            lines[axis] = [(p[axis], q[axis]), (path[a][axis], path[b][axis]), (mid, mid)]
            for (u, v), (r, s) in combinations(lines[axis], 2):
                if (u-r)*(v-s) < 0:
                    cuts.add(F(u-r, (u-r)-(v-s)))
        for t in sorted(cuts):
            out.append((p[0]+t*(q[0]-p[0]),)+tuple(
                max(u+t*(v-u) for u, v in lines[i]) for i in (1, 2)))
    return out


class Checks(unittest.TestCase):
    def test_weighted_geometry(self):
        board = Stable([(1, F(1, 3), 0), (0, 1, 1)])
        for u in product((0, F(1, 24), F(1, 2), 1), repeat=3):
            path = board.canonical(u)
            self.assertTrue(board.contains(path))
            values = [sum(w*min(1, 12*a) for w, a in zip(row, u)) for row in board.rows]
            self.assertEqual(board.bill(path), board.caps(sum(u), values))
        self.assertFalse(board.contains([path[0], path[-1]]))

    def test_sliding(self):
        board = Stable([(1, 0), (1, 1)])
        path = board.canonical((F(1, 2), F(1, 2)))
        x, y, z = path[3]
        path[3:4] = [(x, y, z), (x, y-F(1, 8), z-F(1, 16)),
                     (x, y+F(1, 16), z-F(1, 32)), (x, y, z)]
        self.assertTrue(board.contains(path))
        for k in range(1, len(path)+1):
            new = sliding_max(path, k)
            self.assertTrue(board.contains(new))
            self.assertTrue(all(v <= w for v, w in zip(board.bill(new), board.bill(path))))

    def test_interior_witness(self):
        board, limits, _ = graded(square())
        longest = max(chains(compile_board(square()), (1, 1)), key=len)
        u = [F(int(i in longest), len(longest)) for i in range(board.n)]
        path = board.canonical(u, clearance=F(1, 10000))
        self.assertTrue(board.contains(path))
        self.assertTrue(all(x < y for x, y in zip(board.bill(path), limits[1, 1])))

    def test_window_orders(self):
        # All independent length-four strings over three levels, with common
        # prescribed final maxima. Endpoints of each window move forward.
        for data in product(range(3), repeat=8):
            rows = list(zip(data[:4], data[4:]))+[(2, 2)]
            original = sum(abs((y-x)-(v-u)) for (x, y), (u, v) in pairwise(rows))
            for width in range(1, 5):
                diff = [max(a)-max(b) for j in range(5)
                        for a, b in [tuple(zip(*rows[max(0, j-width):j+1]))]]
                self.assertLessEqual(sum(abs(x-y) for x, y in pairwise(diff)), original)

    def test_grade_windows(self):
        empty = {'levels': [[[0], []], [[1], []]], 'arrows': []}
        for data in (square(), turns('++'), turns('+-'), empty):
            model, limits, h = graded(data)
            order = compile_board(data) if data != empty else None
            for g, caps in limits.items():
                expected = set(chains(order, g)) if order else set()
                trials = {f for q in (1, 2) for f in combinations(range(model.n), q)}
                radius = F(1, 4*(h+1)**len(limits))
                for face in trials | expected:
                    cost = model.caps(1, [sum(row[i] for i in face) for row in model.rows])
                    for sign in (-1, 1):
                        answer = all(x <= y+sign*radius for x, y in zip(cost, caps))
                        self.assertEqual(answer, face in expected)
                if expected:
                    f = max(expected, key=len)
                    u = [F(int(i in f), len(f)) for i in range(model.n)]
                    self.assertTrue(all(x < y for x, y in zip(model.bill(model.canonical(u)), caps)))


if __name__ == '__main__':
    unittest.main()
