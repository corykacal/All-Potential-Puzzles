"""Check the third budget and its constant maps without constructing a mechanism."""
from collections import Counter
from itertools import combinations
import unittest

if __package__:
    from .fork_gap import PLANE, mappings, states
    from .merge_prices import linear_orders
    from .test_bare_diagrams import natural_orders
else:
    from fork_gap import PLANE, mappings, states
    from merge_prices import linear_orders
    from test_bare_diagrams import natural_orders


def planar(first, second):
    return set(combinations(first, 2)).intersection(combinations(second, 2))


def preserves(old, ext):
    """Compare all open intervals directly. All orders here are strict."""
    return old <= ext and all((a, b) in old and (b, c) in old
                              for a, c in old for i, b in ext
                              if i == a and (b, c) in ext)


def third_axis(first, old, plane):
    minima = set(first) - {b for _, b in old}
    # Ancestor lists inherit first-coordinate order.
    ancestors = {x: [m for m in first if m in minima and (m == x or (m, x) in old)]
                 for x in first}
    rank = {x: first.index(ancestors[x][0]) for x in first}
    ext = {(x, y) for x, y in plane if rank[x] >= rank[y]}
    # Each tag means "transport the chosen vertex of this minimum to y".
    tags = {(x, y): next(m for m in reversed(ancestors[y]) if first.index(m) < rank[x])
            for x, y in ext - old}
    return ext, tags


def compatible(old, ext, tags):
    if not preserves(old, ext) or set(tags) != ext - old:
        return False
    if any(m != y and (m, y) not in old for (_, y), m in tags.items()):
        return False
    for a, b in ext:
        for i, c in ext:
            if i == b and ((a, c) not in ext or
                           tags.get((a, c)) != tags.get((b, c), tags.get((a, b)))):
                return False
    return True


def census(n):
    """Normalize the first list to 0..n-1, and exhaust old orders and second lists."""
    first = tuple(range(n))
    count = Counter()
    for parents in natural_orders(n):
        old = {(a, b) for b, row in enumerate(parents) for a in row}
        for second in linear_orders(parents):
            plane = planar(first, second)
            if any(not parents[b] for _, b in plane) or not preserves(old, plane):
                continue
            ext, tags = third_axis(first, old, plane)
            if not compatible(old, ext, tags):
                raise AssertionError((old, plane, tags))
            count[bool(plane - ext), bool(tags)] += 1
    return count


def orders(coords):
    return tuple(tuple(sorted(coords, key=lambda x: coords[x][i])) for i in (0, 1))


class ForkBound(unittest.TestCase):
    def test_all_six_stage_layouts(self):
        # Counts indexed by (some extra arrow removed, some extra arrow kept).
        self.assertEqual(census(6), {(False, False): 720, (True, False): 1259,
                                     (False, True): 1715, (True, True): 2150})

    def test_twelve_stage_game(self):
        first, second = orders(PLANE)
        plane = planar(first, second)
        maps = mappings()
        old = {(a, b) for a, b in maps if a != b}
        self.assertTrue(preserves(old, plane))
        ext, tags = third_axis(first, old, plane)
        self.assertTrue(compatible(old, ext, tags))
        self.assertEqual(plane - ext, {(s, 'rT') for s in ('x', 'xD', 'xE')})
        self.assertEqual(tags, {(s, t): 'l' for s in ('x', 'xD', 'xE') for t in ('lT', 'T')})
        # Fill the actual marker maps, choosing the blank at every origin.
        for (a, b), m in tags.items():
            maps[a, b] = [maps[m, b][states(m).index((m, ''))]] * len(states(a))
        for (a, b), f in maps.items():
            for (i, c), g in maps.items():
                if i == b:
                    self.assertEqual([g[t] for t in f], maps[a, c])

    def test_comparable_minima_can_break_the_recipe(self):
        # Old minima s and h become comparable in the plane.
        coords = dict(g=(0, 60), s=(10, 10), h=(20, 50), x=(30, 0),
                      a=(15, 61), b=(33, 53), z=(40, 40), t=(50, 70))
        old = set(combinations('gat', 2)) | set(combinations('hbt', 2))
        old.update([('s', 'z'), ('x', 'z')])
        for connected in (False, True):
            if connected:
                coords['u'] = (12, 75)
                old.update([('s', 'u'), ('g', 'u')])
            first, second = orders(coords)
            plane = planar(first, second)
            self.assertTrue(preserves(old, plane))
            self.assertIn(('s', 'h'), plane)
            ext, tags = third_axis(first, old, plane)
            self.assertFalse(compatible(old, ext, tags))
            # If z is a singleton, its image in t would have to be in both
            # disjoint images from a and b. No choice of constants can work.
            self.assertLessEqual({('s', 'a'), ('x', 'b'), ('z', 't')}, ext)


if __name__ == '__main__':
    unittest.main()
