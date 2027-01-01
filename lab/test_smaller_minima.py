"""Exact checks for the thirteen-stage, three-outcome fork."""
from itertools import combinations, permutations, product
import unittest

if __package__:
    from .test_forced_minima import STAGES, bounded, plane, projection, sweep
    from .test_partial_forks import constant_sources
    from .filtration import compile_board
else:
    from test_forced_minima import STAGES, bounded, plane, projection, sweep
    from test_partial_forks import constant_sources
    from filtration import compile_board

FIRST = 'lWmUanLrbRQHV'
SECOND = 'rQmVbnRlaLWHU'
EXTRA = {('m', t) for t in 'anbLRH'}
SIZES = dict(l=3, n=1, r=3, m=1, a=2, b=2, W=2, Q=2, L=3, R=3, H=3, U=2, V=2)


def game():
    # Source marks blank, inner, outer. L and R use index 2 for n.
    # H orders the origins l, n, r.
    covers = {
        'lW': [0, 0, 1], 'la': [0, 1, 0], 'aL': [0, 1], 'nL': [2],
        'rQ': [0, 0, 1], 'rb': [0, 1, 0], 'bR': [0, 1], 'nR': [2],
        'WH': [0, 0], 'LH': [0, 0, 1], 'RH': [2, 2, 1], 'QH': [2, 2],
        'WU': [0, 1], 'mU': [0], 'QV': [0, 1], 'mV': [0],
    }
    maps = {tuple(k): v for k, v in covers.items()}
    while True:
        before = len(maps)
        for (x, y), f in list(maps.items()):
            for (u, z), g in list(maps.items()):
                if y == u:
                    image = [g[j] for j in f]
                    if maps.setdefault((x, z), image) != image:
                        raise AssertionError(('Inconsistent maps', x, y, z))
        if len(maps) == before:
            return maps


def layouts(stages, old, forbidden):
    # Reuse the fifteen-stage order search. Lock every omitted symbol
    # in the same fixed prefix in both orders, then remove the prefix.
    prefix = ''.join(x for x in STAGES if x not in stages)
    padding = set(combinations(prefix, 2)) | set(product(prefix, stages))
    for a, b in sweep(set(old) | padding, forbidden):
        yield a[len(prefix):], b[len(prefix):]


def preserves(old, pairs, stages):
    return old <= pairs and all((x, t) in old and (t, y) in old
                                 for x, y in old for t in stages
                                 if (x, t) in pairs and (t, y) in pairs)


def certifies(stages, old, first, second, separate):
    pairs = {(x, y) for x, y in plane(first, second) if x in stages and y in stages}
    if not preserves(old, pairs, stages):
        return False
    if separate:
        minima = set(stages) - {y for x, y in old}
        return not pairs.intersection(permutations(minima, 2))
    tags = constant_sources(stages, old, pairs)
    if tags is None:
        return False
    # Check the proposed constants directly, including every mixed composite.
    if set(tags) != pairs - old or any(m != y and (m, y) not in old
                                      for (_, y), m in tags.items()):
        return False
    return all(tags.get((x, z)) == tags.get((y, z), tags.get((x, y)))
               for x, y in pairs for u, z in pairs if y == u)


def find_witness(stages, old, separate, witnesses):
    # Restrict a previous certificate when possible. Always verify its
    # restriction anew since deleting stages can expose new minima.
    if any(certifies(stages, old, a, b, separate)
           for a, b in witnesses if set(stages) <= set(a)):
        return
    forbidden = set(bounded(old))
    if separate:
        minima = set(stages) - {y for x, y in old}
        forbidden.update(permutations(minima, 2))
    for a, b in layouts(stages, old, forbidden):
        if certifies(stages, old, a, b, separate):
            witnesses.append((a, b))
            return
    raise AssertionError(('Missing certificate', stages, separate))


def one_axis(stages, old):
    # A disjoint union of chains has no induced two-pronged fork in either direction.
    return not any((x, y) not in old and (y, x) not in old and
                   any(((x, t) in old and (y, t) in old) or
                       ((t, x) in old and (t, y) in old) for t in stages)
                   for x, y in combinations(stages, 2))


class SmallerMinima(unittest.TestCase):
    def test_forced_pair_and_third_rank(self):
        maps = game()
        old = set(maps)
        pairs = plane(FIRST, SECOND)
        self.assertEqual(len(old), 25)
        self.assertTrue(preserves(old, pairs, FIRST))
        self.assertEqual(pairs, old | EXTRA)
        forbidden = set(bounded(old))
        self.assertEqual(len(forbidden), 74)
        self.assertCountEqual(layouts(FIRST, old, forbidden), [(FIRST, SECOND), (SECOND, FIRST)])
        grades = {x: (FIRST.index(x), SECOND.index(x), int(x in 'mUV')) for x in FIRST}
        self.assertEqual({(x, y) for x, y in pairs if grades[x][2] <= grades[y][2]}, old)
        board = compile_board({
            'levels': [[grades[x], [[j] for j in range(SIZES[x])]] for x in FIRST],
            'arrows': [[grades[x], grades[y], image] for (x, y), image in maps.items()]})
        self.assertEqual(len(board['controls']), 29)
        self.assertEqual(len(board['allowed_pairs']), sum(map(len, maps.values())))

    def test_three_obstructions(self):
        for omit, left, right in [('', 'a', 'n'), ('a', 'L', 'b'), ('b', 'a', 'R')]:
            stages = FIRST.replace(omit, '') if omit else FIRST
            old = {(x, y): f for (x, y), f in game().items() if x in stages and y in stages}
            forbidden = set(projection(old))
            self.assertEqual(len(forbidden), 52 if omit else 66)
            viable = list(layouts(stages, old, forbidden))
            self.assertEqual(len(viable), 168 if omit else 72)
            for a, b in viable:
                pairs = plane(a, b)
                self.assertTrue(set(old) <= pairs and pairs.isdisjoint(forbidden))
                self.assertTrue({('m', left), ('m', right)} <= pairs)
            self.assertTrue(set(old[left, 'H']).isdisjoint(old[right, 'H']))

    def test_every_proper_induced_order(self):
        pairs = set(game())
        separated, extended = [], []
        total = one = two_or_less = 0
        for size in range(len(FIRST)-1, 0, -1):
            for stages in combinations(FIRST, size):
                total += 1
                old = {(i, j) for i, j in pairs if i in stages and j in stages}
                find_witness(stages, old, True, separated)
                if set(FIRST) - set(stages) in ({'a'}, {'b'}):
                    continue
                find_witness(stages, old, False, extended)
                two_or_less += 1
                one += one_axis(stages, old)
        self.assertEqual((total, one, two_or_less-one), (8190, 1319, 6869))


if __name__ == '__main__':
    unittest.main()
