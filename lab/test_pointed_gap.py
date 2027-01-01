"""Twelve-setting example and optional nine-setting census."""
from itertools import combinations
import sys
import unittest

if __package__:
    from .test_planar_minima import representatives
    from .test_smaller_minima import bounded, layouts, plane, preserves, projection
else:
    from test_planar_minima import representatives
    from test_smaller_minima import bounded, layouts, plane, preserves, projection

FIRST = 'lWmUanrbRQHV'
SECOND = 'rQmVbnlRaWHU'


def game():
    covers = {
        'lW': '001', 'la': '010', 'lR': '100', 'WU': '01', 'WH': '00',
        'mU': '0', 'mV': '0', 'aH': '00', 'nR': '4', 'rb': '010',
        'rQ': '001', 'bR': '23', 'RH': '00112', 'QH': '11', 'QV': '01',
    }
    maps = {tuple(x): list(map(int, z)) for x, z in covers.items()}
    while True:
        size = len(maps)
        for (a, b), f in list(maps.items()):
            for (d, c), g in list(maps.items()):
                if d == b:
                    image = [g[i] for i in f]
                    if maps.setdefault((a, c), image) != image:
                        raise AssertionError("two routes disagree")
        if len(maps) == size:
            return maps


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b


def transpose(rows):
    result = [0]*len(rows)
    for i, row in enumerate(rows):
        for j in bits(row):
            result[j] |= 1 << i
    return result


def solve(old, separate=True):
    """Each mask contains strict successors. Return a pair of complete lists or None."""
    n = len(old)
    full = (1 << n)-1
    down = transpose(old)
    # Ban new comparisons between stages sharing a bound, plus minima if asked.
    bans = [sum(1 << j for j in bits(full ^ (old[i] | down[i] | (1 << i)))
                if down[i] & down[j] or old[i] & old[j]
                or separate and not down[i] and not down[j]) for i in range(n)]

    def search(up, back, forbid, rev, stack):
        while stack:
            k, i, j = stack.pop()
            if up[k][i] >> j & 1:
                continue
            if up[k][j] >> i & 1:
                return None
            # Insert i<j into list k with all transitive consequences.
            right = up[k][j] | (1 << j)
            left = back[k][i] | (1 << i)
            for x in bits(left):
                for y in bits(right & ~up[k][x]):
                    if forbid[x] >> y & 1:
                        stack.append((1-k, y, x))
                    elif up[1-k][x] >> y & 1:
                        # x<y is new to the intersection. Ban y<z whenever
                        # x<z was old, and z<x whenever z<y was old.
                        for z in bits(old[x] & ~forbid[y]):
                            forbid[y] |= 1 << z
                            rev[z] |= 1 << y
                            for axis in (0, 1):
                                if up[axis][y] >> z & 1:
                                    stack.append((1-axis, z, y))
                        for z in bits(down[y] & ~rev[x]):
                            forbid[z] |= 1 << x
                            rev[x] |= 1 << z
                            for axis in (0, 1):
                                if up[axis][z] >> x & 1:
                                    stack.append((1-axis, x, z))
                up[k][x] |= right
            for y in bits(right):
                back[k][y] |= left
        # Branch first on pairs whose order forces the opposite in the other list.
        for required in (True, False):
            for k in (0, 1):
                for i in range(n):
                    choices = full ^ (up[k][i] | back[k][i] | (1 << i))
                    if required:
                        choices &= forbid[i] & rev[i]
                    if choices:
                        j = (choices & -choices).bit_length()-1
                        return (search([v[:] for v in up], [v[:] for v in back],
                                       forbid[:], rev[:], [(k, i, j)])
                                or search(up, back, forbid, rev, [(k, j, i)]))
        return up
    return search([old[:], old[:]], [down[:], down[:]], bans, bans[:], [])


def checked(old, separate):
    """Validate a positive answer without reusing any propagated bans."""
    pair = solve(old, separate)
    if pair is None:
        return False
    for line in pair:
        assert sorted(r.bit_count() for r in line) == list(range(len(line)))
        for i, row in enumerate(line):
            assert row == sum(1 << j for j, v in enumerate(line)
                              if v.bit_count() < row.bit_count())
    both = [a & b for a, b in zip(*pair)]
    above = transpose(both)
    down = transpose(old)
    for i, row in enumerate(old):
        assert row & ~both[i] == 0
        if separate and not down[i]:
            assert all(down[j] for j in bits(both[i]))
        for j in bits(row):
            assert both[i] & above[j] == row & down[j]
    return True


class PointedGap(unittest.TestCase):
    def test_forced_order(self):
        old = set(game())
        extra = {('m', y) for y in 'abnRH'}
        pairs = plane(FIRST, SECOND)
        self.assertEqual(len(old), 22)
        self.assertEqual(pairs, old | extra)
        self.assertTrue(preserves(old, pairs, FIRST))
        self.assertEqual({(i, j) for i, j in pairs if (i in 'mUV') <= (j in 'mUV')}, old)
        bans = set(bounded(old))
        self.assertEqual(len(bans), 62)
        self.assertCountEqual(layouts(FIRST, old, bans), [(FIRST, SECOND), (SECOND, FIRST)])

    def test_all_marker_layouts(self):
        maps = game()
        bans = set(projection(maps))
        self.assertEqual(len(bans), 54)
        count = 0
        for f, g in layouts(FIRST, maps, bans):
            count += 1
            pairs = plane(f, g)
            # Each U,V is covered by its origin l,r. Routes onward to H are
            # therefore forced constant even when that final arrow is extra.
            for z, origin in (('U', 'l'), ('V', 'r')):
                self.assertEqual(set(maps[origin, z]), {0, 1})
                self.assertEqual(len(set(maps[origin, 'H'])), 1)
            forced = []
            for z, origin in zip('UVabn', 'lrabn'):
                if ('m', z) in pairs and (z, 'H') in pairs:
                    forced.append(set(maps[origin, 'H']))
            self.assertTrue(len(forced) >= 2 and not set.intersection(*forced)
                            or any(('n', z) in pairs and (z, 'H') in pairs
                                   and set(maps['n', 'H']).isdisjoint(maps[origin, 'H'])
                                   for z, origin in (('U', 'l'), ('V', 'r'))))
        self.assertEqual(count, 312)

    def test_proper_induced_orders(self):
        g = game()
        for size in range(1, 13):
            for stages in combinations(FIRST, size):
                old = [sum(1 << i for i, y in enumerate(stages) if (x, y) in g)
                       for x in stages]
                self.assertEqual(checked(old, True), size < 12)
                if size == 12:
                    self.assertTrue(checked(old, False))

    @unittest.skipUnless('--nine' in sys.argv, "optional nine-stage census")
    def test_nine(self):
        for n, total, separated in ((8, 16999, 15573), (9, 183231, 147626)):
            count = ok = 0
            for parents in representatives(n):
                count += 1
                old = transpose([sum(1 << x for x in row) for row in parents])
                if checked(old, True):
                    ok += 1
                else:
                    self.assertFalse(checked(old, False), old)
            self.assertEqual((count, ok), (total, separated))


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0]])
