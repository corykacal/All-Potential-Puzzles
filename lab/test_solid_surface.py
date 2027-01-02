"""Rational solid, witness paths and checks for research/universal/solid_surface.md."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, pairwise
import unittest

if __package__:
    from .filtration import square, turns
    from .projection_surface import Surface, diagram, trim
else:
    from filtration import square, turns
    from projection_surface import Surface, diagram, trim


@dataclass(frozen=True)
class Cell:
    """One closed convex cell. Every affine slack must be nonnegative."""
    x0: int
    z0: int
    half: int
    slope: int
    ramp: int = 0       # +1 entrance, -1 exit, 0 slot
    branch: int = 0     # +k linear up to 1/k, -k constant from 1/k
    gain: F = F(1)

    def slacks(self, point):
        x, y, z = point
        x, t = x-self.x0, z-self.z0
        d = t if self.half == 0 else 2-t
        bounds = (t-self.half, self.half+1-t)
        if self.ramp:
            low = d-1 if self.ramp == 1-2*self.half else 0
            m = self.slope
            return bounds+(y-low, low+1-y, x+1,
                           x-m+y+(m+2)*(1-d), (m+1)*d-x)
        x -= self.slope*t
        phi = 0
        if self.branch > 0:
            phi = self.branch*y
            bounds += (1-phi,)
        elif self.branch < 0:
            phi = 1
            bounds += (-self.branch*y-1,)
        return bounds+(y, 1-y, x+1, x-self.gain*phi+2*(1-d), 2*d-x)

    def clip(self, p, q):
        """Interval of segment parameters inside this polytope."""
        z = self.z0+self.half
        if max(p[2], q[2]) < z or min(p[2], q[2]) > z+1:
            return None
        lo, hi = F(0), F(1)
        for a, b in zip(self.slacks(p), self.slacks(q)):
            if max(a, b) < 0:
                return None
            if a < 0:
                lo = max(lo, F(-a, b-a))
            if b < 0:
                hi = min(hi, F(a, a-b))
        return (lo, hi) if lo <= hi else None

    def interior(self):
        t = self.half+F(1, 2)
        if self.ramp:
            y = 0 if self.ramp == 1-2*self.half else F(1, 2)
            x = F(self.slope, 2)
        else:
            x = self.slope*t+F(1, 2)
            y = F(1, 2)
            if self.branch > 0:
                y = F(1, 2*self.branch)
            elif self.branch < 0:
                y += F(1, -2*self.branch)
        return self.x0+x, y, self.z0+t


@dataclass(frozen=True)
class Solid:
    """Use the panel construction's groups and directions, with new geometry."""
    n: int
    groups: tuple

    def __post_init__(self):
        Surface(self.n, self.groups)
        for group in self.groups:
            if isinstance(group, dict) and any(not isinstance(w, (int, F)) or not 0 < w <= 1
                                               for w in group.values()):
                raise ValueError('Stage gains must be positive rational values at most one')

    @staticmethod
    def gain(i, group):
        return group.get(i, 0) if isinstance(group, dict) else int(i in group)

    @property
    def slopes(self):
        return tuple(3*j for j in range(1, len(self.groups)+1))

    @property
    def width(self):
        return 2*sum(self.slopes)

    @property
    def height(self):
        return 4+2*len(self.groups)

    @property
    def peak(self):
        return 1+max(self.slopes)

    def cells(self):
        for i in range(self.n):
            x, z = i*self.width, i*self.height
            for h in (0, 1):
                yield Cell(x, z, h, self.peak, ramp=1)
            z += 2
            for s, group in zip(self.slopes, self.groups):
                for h in (0, 1):
                    for b in ((self.n+1, -self.n-1) if i in group else (0,)):
                        yield Cell(x, z, h, s, branch=b, gain=self.gain(i, group))
                x, z = x+2*s, z+2
            for h in (0, 1):
                yield Cell(x, z, h, self.peak, ramp=-1)

    def canonical(self, shares):
        if len(shares) != self.n or any(not 0 <= u <= 1 for u in shares):
            raise ValueError('One setting per stage in the unit interval')
        path = [(0, 0, 0)]
        for i, u in enumerate(map(F, shares)):
            x, z = i*self.width, i*self.height
            path.extend(((x+self.peak-u, u, z+1), (x, u, z+2)))
            z += 2
            for s, group in zip(self.slopes, self.groups):
                phi = self.gain(i, group)*min(1, (self.n+1)*u)
                path.extend(((x+s+phi, u, z+1), (x+2*s, u, z+2)))
                x, z = x+2*s, z+2
            path.extend(((x+self.peak-u, u, z+1), (x, 0, z+2)))
        return path

    def limits(self, allowances):
        if len(allowances) != len(self.groups):
            raise ValueError('One allowance per slot')
        base = 4*(self.n*self.peak-1)
        return (self.n*self.width+base, 2)+tuple(
            base+2*self.n*sum(abs(s-t) for t in self.slopes)+2*b
            for s, b in zip(self.slopes, allowances))

    def signed_readings(self, point):
        x, y, z = point
        return (x, y)+tuple(x-s*z for s in self.slopes)

    def bill(self, path):
        costs = [0]*(2+len(self.groups))
        for p, q in pairwise(map(self.signed_readings, path)):
            for i, (a, b) in enumerate(zip(p, q)):
                costs[i] += abs(a-b)
        return tuple(costs)

    def contains_path(self, path):
        cells = list(self.cells())
        for p, q in pairwise(path):
            intervals = (cell.clip(p, q) for cell in cells)
            end = 0
            for a, b in sorted(pair for pair in intervals if pair is not None):
                if a > end:
                    break
                end = max(end, b)
            if end < 1:
                return False
        return True


def solid_diagram(data):
    surface, caps = diagram(data)
    model = Solid(surface.n, surface.groups)
    base = surface.limits([0]*len(surface.groups))
    return model, {g: model.limits([F(a-b, 2) for a, b in zip(old[3:], base[3:])])
                   for g, old in caps.items()}


def mix(a, b, t):
    return tuple(x+t*(y-x) for x, y in zip(a, b))


def timed(path):
    progress = 0
    yield progress, path[0]
    for p, q in pairwise(path):
        progress += abs(p[0]-q[0])+abs(p[1]-q[1])
        yield progress, q


def deform(model, path, fraction):
    """Interpolate to the canonical path at the same accumulated xy travel."""
    weights = []
    for i in range(model.n):
        z = i*model.height+1
        p, q = next((a, b) for a, b in pairwise(path) if a[2] < z <= b[2])
        weights.append(mix(p, q, F(z-p[2], q[2]-p[2]))[1])
    ref = list(timed(model.canonical(weights)))

    def at(s):
        (a, p), (b, q) = next(pair for pair in pairwise(ref)
                              if pair[0][0] <= s <= pair[1][0])
        return mix(p, q, F(s-a, b-a))

    result = [path[0]]
    for (a, p), (b, q) in pairwise(timed(path)):
        for s, target in ref:
            if a < s < b:
                result.append(mix(mix(p, q, F(s-a, b-a)), target, fraction))
        result.append(mix(q, at(b), fraction))
    return result


class SolidChecks(unittest.TestCase):
    def test_full_dimension_and_segments(self):
        model = Solid(3, ((0, 1, 2), (1,), (0, 2)))
        cells = list(model.cells())
        self.assertEqual(len(cells), 3*(4+6)+2*6)
        for cell in cells:
            self.assertGreater(min(cell.slacks(cell.interior())), 0)
        for i, j in combinations(range(11), 2):
            shares = (F(i, 9), F(j-i-1, 9), F(10-j, 9))
            path = model.canonical(shares)
            self.assertTrue(model.contains_path(path))
            costs = model.bill(path)
            sums = [sum(min(1, shares[u]*4) for u in g) for g in model.groups]
            self.assertEqual(costs, model.limits(sums))
            trimmed = model.bill(model.canonical(trim(shares)))
            self.assertTrue(all(x <= y for x, y in zip(trimmed, costs)))
        self.assertFalse(model.contains_path([path[0], path[-1]]))

    def test_three_meters(self):
        model = Solid(5, (tuple(range(5)),))
        self.assertEqual(model.limits([4]), (106, 2, 84))
        self.assertEqual(model.limits([5]), (106, 2, 86))
        for k in range(1, 6):
            for face in combinations(range(5), k):
                path = model.canonical([F(int(i in face), k) for i in range(5)])
                self.assertTrue(model.contains_path(path))
                self.assertEqual(model.bill(path), (106, 2, 76+2*k))
                axes = [(x, y, x-3*z) for x, y, z in path]
                self.assertEqual(tuple(sum(abs(q[i]-p[i]) for p, q in pairwise(axes))
                                       for i in range(3)), model.bill(path))

    def test_reversals(self):
        model = Solid(3, ((0, 1, 2), (0,), (2,)))
        shares = (F(1, 3),)*3
        path = model.canonical(shares)
        expected = model.bill(path)
        # Lower x at a slot boundary, change the ramp, cross the peak
        # repeatedly, and reverse in the middle of a slot.
        x, y, z = path[4]
        path[4] = x-F(1, 8), y, z
        x, y, z = path[3]
        path[3:4] = [(x, y, z), (x, y, z-F(1, 40)), (x, y, z)]
        x, y, z = path[1]
        path[1:2] = [(x/2, y/4, F(1, 2)), (x, y, z),
                     (x, y, z+F(1, 40)), (x, y, z-F(1, 40)), (x, y, z)]
        self.assertTrue(model.contains_path(path))
        bill = model.bill(path)
        self.assertEqual(bill[:2], expected[:2])
        self.assertGreater(bill[2], expected[2])
        self.assertGreater(sum(abs(p[2]-q[2]) for p, q in pairwise(path)), path[-1][2])
        for step in range(1, 9):
            altered = deform(model, path, F(step, 8))
            self.assertTrue(model.contains_path(altered))
            cost = model.bill(altered)
            self.assertTrue(all(x <= y for x, y in zip(cost, bill)))
        self.assertEqual(cost, expected)

    def test_grade_prices(self):
        for data in (square(), turns('++'), turns('+-')):
            source, old = diagram(data)
            target, new = solid_diagram(data)
            self.assertEqual(target.groups, source.groups)
            self.assertEqual(new.keys(), old.keys())
            zero = [0]*len(target.groups)
            for grade in new:
                self.assertEqual(tuple(x-y for x, y in zip(new[grade][2:], target.limits(zero)[2:])),
                                 tuple(x-y for x, y in zip(old[grade][3:], source.limits(zero)[3:])))


if __name__ == '__main__':
    unittest.main()
