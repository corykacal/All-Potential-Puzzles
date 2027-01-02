"""Independent checks for the planar stroke game in research/travel/portal_cost.md."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import cos, dist, floor, pi, prod, sin, tau
import unittest


def add(a, b, moduli):
    return tuple((x + y) % m for x, y, m in zip(a, b, moduli))


def indices(moduli, steps):
    """Orders of successive quotient generators in the given weight order."""
    subgroup = {tuple(0 for _ in moduli)}
    ds = []
    for step in steps:
        old = len(subgroup)
        todo = list(subgroup)
        while todo:
            y = add(todo.pop(), step, moduli)
            if y not in subgroup:
                subgroup.add(y)
                todo.append(y)
        ds.append(len(subgroup) // old)
    return ds if len(subgroup) == prod(moduli) else None


def grade(mask, weights):
    return sum(w for i, w in enumerate(weights) if mask >> i & 1)


def prediction(ds, weights):
    bars = Counter()
    for mask in range(1 << len(ds)):
        dim, birth = mask.bit_count(), grade(mask, weights)
        bars[dim, birth, None] += 1
        for i, d in enumerate(ds):
            if d > 1 and not (mask >> i & 1):
                bars[dim, birth, birth + weights[i]] += (d-1)*prod(ds[i+1:])
    return bars


def direct_bars(moduli, steps, weights, prime):
    """Build the original lifted faces. Reduce their oriented boundaries."""
    sheets = list(product(*(range(m) for m in moduli)))
    cells = sorted((grade(mask, weights), mask, sheet)
                   for mask in range(1 << len(steps)) for sheet in sheets)
    pos = {(mask, sheet): k for k, (_, mask, sheet) in enumerate(cells)}
    pivots, births, intervals = {}, set(), Counter()
    for k, (value, mask, sheet) in enumerate(cells):
        col = Counter()
        sign = 1
        for j, step in enumerate(steps):
            if mask >> j & 1:
                face = mask ^ (1 << j)
                col[pos[face, sheet]] -= sign
                col[pos[face, add(sheet, step, moduli)]] += sign
                sign = -sign
        col = {i: a % prime for i, a in col.items() if a % prime}
        while col and max(col) in pivots:
            p = max(col)
            factor = col[p]
            for i, a in pivots[p].items():
                b = (col.get(i, 0) - factor * a) % prime
                if b:
                    col[i] = b
                else:
                    col.pop(i, None)
        if not col:
            births.add(k)
            continue
        p = max(col)
        inv = pow(col[p], -1, prime)
        pivots[p] = {i: a*inv % prime for i, a in col.items()}
        births.remove(p)
        b, face, _ = cells[p]
        if b < value:
            intervals[face.bit_count(), b, value] += 1
    for k in births:
        b, face, _ = cells[k]
        intervals[face.bit_count(), b, None] += 1
    return intervals


def circle(radius, turn):
    return radius*cos(tau*turn), radius*sin(tau*turn)


def differences(x, sign):
    a, b, c = x
    return b-2*a, c-2*b, a-2*sign*c


def preimage(y, sign):
    a = (4*sign*y[0]+2*sign*y[1]+y[2]) / (1-8*sign)
    b = 2*a+y[0]
    return a, b, 2*b+y[1]


def squash(x):
    return floor(x) + max(0, 2*(x-floor(x))-1)


def shift(y):
    """Test lattice (3,0,0), (5,2,0), (-2,0,3) with a fractional shear."""
    z = [2*t-squash(t) for t in y]
    out = Q(0)
    for bits in product((0, 1), repeat=2):
        a, b = [floor(t)+d for t, d in zip(z, bits)]
        weight = prod(1-abs(t-v) for t, v in zip(z, (a, b)))
        out += weight * floor(Q(5*a, 2)-Q(2*b, 3))
    return out


class PortalCost(unittest.TestCase):
    def test_aligned_challenge_and_explicit_crossing(self):
        for sign, d in ((1, 7), (-1, 9)):
            costs = []
            for tick in range(241):
                x = tuple(Q(tick*j, 240*d) for j in (1, 2, 4))
                self.assertEqual(differences(x, sign), (0, 0, -sign*Q(tick, 240)))
                cost = sum(dist(circle(10, 2*a*s), circle(30, b))
                           for a, b, s in zip(x, x[1:]+x[:1], (1, 1, sign)))
                costs.append(cost)
            self.assertAlmostEqual(min(costs), 60)
            self.assertAlmostEqual(max(costs), 80)
            self.assertAlmostEqual(costs[120], 80)
            self.assertAlmostEqual(costs[-1], 60)

    def test_moving_dials_and_sector_offsets(self):
        start = (Q(2, 7), Q(3, 10), Q(1, 8))
        shift = (Q(9, 4), Q(-5, 3), Q(-1, 8))
        entry = (Q(-1, 4), Q(1, 12), Q(1, 8))
        exit_ = (Q(1, 4), Q(1, 7), Q(0))
        residual = tuple(a+b-c for a, b, c in zip(shift[1:]+shift[:1], exit_, entry))
        for sign in (-1, 1):
            base = differences(start, sign)
            delta = preimage(residual, sign)
            for i in range(21):
                s = Q(i, 20)
                x = tuple(a+s*b for a, b in zip(start, delta))
                y = differences(x, sign)
                for a, b, r in zip(y, base, residual):
                    self.assertEqual(a + (1-s)*r, b + r)
                for j, gain in enumerate((2, 2, 2*sign)):
                    k = (j+1) % 3
                    entry_rotation = gain*(x[j]-start[j]) - s*entry[j]
                    exit_rotation = x[k]-start[k] - s*(shift[k]+exit_[j])
                    self.assertEqual(entry_rotation, exit_rotation)

    def test_each_challenge_boundary(self):
        # A nonzero cellular boundary cannot bound in a lower-dimensional skeleton.
        for sign, d in ((1, 7), (-1, 9)):
            steps = (4*sign, 2*sign, 1)
            for dim in range(1, 4):
                faces = set()
                for i in range(dim):
                    for side in (0, 1):
                        faces.add((i, side*steps[i] % d))
                self.assertEqual(len(faces), 2*dim)
                def price(mismatch):
                    a, b, c = preimage(mismatch, sign)
                    start, end = (2*a, 2*b, 2*sign*c), (b, c, a)
                    return sum(dist(circle(10, u), circle(30, v))
                               for u, v in zip(start, end))
                for axis in range(dim):
                    for side in (0, 1):
                        midpoint = [Q(1, 2)]*dim + [Q(0)]*(3-dim)
                        midpoint[axis] = Q(side)
                        self.assertAlmostEqual(price(midpoint), 60 + 20*(dim-1))
                center = [Q(1, 2)]*dim + [Q(0)]*(3-dim)
                self.assertAlmostEqual(price(center), 60 + 20*dim)

    def test_barcode_seven_or_nine(self):
        for sign, d in ((1, 7), (-1, 9)):
            steps = [(j % d,) for j in (4*sign, 2*sign, 1)]
            for p in (2, 3, 5, 7):
                bars = direct_bars((d,), steps, (20, 20, 20), p)
                for slack, expected in ((0, [d, 0, 0, 0]),
                                        (20, [1, 2*d+1, 0, 0]),
                                        (40, [1, 3, d+2, 0]),
                                        (60, [1, 3, 3, 1])):
                    ranks = [sum(count for (i, b, e), count in bars.items()
                                 if i == j and b <= slack and (e is None or slack < e))
                             for j in range(4)]
                    self.assertEqual(ranks, expected)
                for w in ((20, 20, 20), (10, 17, 31)):
                    self.assertEqual(direct_bars((d,), steps, w, p), prediction([d, 1, 1], w))

    def test_small_covers(self):
        cases = 0
        for group in ((2,), (3,), (4,), (2, 2)):
            elements = list(product(*(range(m) for m in group)))
            for steps in product(elements, repeat=3):
                ds = indices(group, steps)
                if ds is None:
                    continue
                cases += 1
                for weights in ((1, 1, 1), (1, 2, 3), (1, 3, 8)):
                    for p in (2, 3, 5):
                        self.assertEqual(direct_bars(group, steps, weights, p),
                                         prediction(ds, weights))
        self.assertEqual(cases, 131)

    def test_noncyclic_and_multiple_releases(self):
        cases = [((12,), [(6,), (4,), (1,)], [2, 3, 2]),
                 ((2, 4), [(0, 2), (1, 1), (0, 1)], [2, 2, 2]),
                 ((2, 3, 2), [(1, 1, 0), (0, 2, 0), (1, 2, 1), (0, 0, 0)], [6, 1, 2, 1])]
        for group, steps, ds in cases:
            self.assertEqual(indices(group, steps), ds)
            weights = (1, 3, 4, 5)[:len(ds)]
            for p in (2, 3, 5, 7):
                self.assertEqual(direct_bars(group, steps, weights, p), prediction(ds, weights))

    def test_filtered_untwisting(self):
        def price(x, y):
            return sum(w for w, t in zip((2, 2, 5), (x, *y)) if t != floor(t))
        for y in product((Q(j, 8) for j in range(-4, 13)), repeat=2):
            fy = tuple(map(squash, y))
            ffy = tuple(map(squash, fy))
            h, h2 = shift(y), shift(fy)
            self.assertEqual(shift((y[0]+2, y[1]-3)), h+7)
            for x, direction in product((Q(0), Q(1, 3)), (-1, 1)):
                self.assertLessEqual(price(x+direction*h, fy), price(x, y))
                for t in (Q(0), Q(1, 2), Q(1)):
                    self.assertLessEqual(price(x+t*direction*(h-h2), ffy), price(x, y))
                    base = tuple(t*a+(1-t)*b for a, b in zip(y, ffy))
                    self.assertLessEqual(price(x, base), price(x, y))

    def test_single_rotating_disk(self):
        # Count connected intervals on a fine unwrapped grid, independently
        # of the derivative calculation. The end samples exceed every cap.
        for pulley, counts in (
            (5, {19: 0, 20: 1, 50: 1, 51: 3, 54: 3, 57: 3, 58: 1,
                 80: 1, 82: 3, 89: 1, 112: 1, 114: 3, 120: 3, 121: 1}),
            (10, {20: 1, 51: 1, 57: 1, 82: 1, 121: 1}),
        ):
            costs = [dist((10, 0), circle(30, k/4096)) + tau*pulley*abs(k/4096)
                     for k in range(-20480, 20481)]
            self.assertGreater(min(costs[0], costs[-1]), max(counts))
            for limit, count in counts.items():
                self.assertEqual(sum(a > limit >= b for a, b in zip(costs, costs[1:])), count)
            if pulley == 5:
                self.assertAlmostEqual(max(costs[20480:24577]), 57.4038505, places=5)
                self.assertAlmostEqual(min(costs[23552:24577]), 50.5553179, places=5)
                self.assertAlmostEqual(costs[24576], 20 + 10*pi)


if __name__ == "__main__":
    unittest.main()
