"""Exhaust the two-axis orderings of the fifteen-stage marker puzzle."""
from itertools import combinations, product
import unittest

if __package__:
    from .filtration import compile_board
else:
    from filtration import compile_board

FIRST = 'wlWmUanLrbRqQHV'
SECOND = 'qrQmVbnRlaLwWHU'
STAGES = ''.join(sorted(FIRST))


def game():
    # l and r carry blank, inner, outer in that order. H lists w,l,n,r,q.
    # W and Q put the single outside origin before the two retained bits.
    covers = {
        'wW': [0], 'lW': [1, 1, 2], 'la': [0, 1, 0],
        'nL': [1], 'aL': [0, 0], 'nR': [1], 'bR': [0, 0],
        'rb': [0, 1, 0], 'rQ': [1, 1, 2], 'qQ': [0],
        'WH': [0, 1, 1], 'LH': [1, 2], 'RH': [3, 2], 'QH': [4, 3, 3],
        'WU': [0, 0, 1], 'mU': [0], 'QV': [0, 0, 1], 'mV': [0],
    }
    maps = {tuple(pair): xs for pair, xs in covers.items()}
    while True:
        before = len(maps)
        for (x, y), f in list(maps.items()):
            for (u, z), g in list(maps.items()):
                if y == u:
                    image = [g[i] for i in f]
                    if maps.setdefault((x, z), image) != image:
                        raise AssertionError(('Game does not commute', x, y, z))
        if len(maps) == before:
            return maps


def projection(maps):
    """Forbid x→y whenever some old map could not then factor through it."""
    for x, y in product(STAGES, repeat=2):
        if x == y or (x, y) in maps or (y, x) in maps:
            continue
        for z in STAGES:
            if (x, z) in maps and (y, z) in maps:
                if not set(maps[x, z]) <= set(maps[y, z]):
                    yield x, y
                    break
            if (z, x) in maps and (z, y) in maps:
                f, g = maps[z, x], maps[z, y]
                if len(set(zip(f, g))) > len(set(f)):
                    yield x, y
                    break


def sweep(old, forbidden):
    """Branch on unset comparisons after closing both lists under their implications.

    A forbidden x→y combined with x before y in one list forces y before x
    in the other. A completed branch gives one ordered pair of total orders.
    """
    idx = STAGES.index
    n = len(STAGES)
    by = [(idx(i), idx(j)) for i, j in forbidden]
    starts = [sum(1 << idx(b) for a, b in old if a == i) for i in STAGES]

    def branch(lists):
        while True:
            changed = False
            for order in lists:
                for k in range(n):
                    mask = 1 << k
                    for i in range(n):
                        if order[i] & mask:
                            order[i] |= order[k]
                if any(row & (1 << i) for i, row in enumerate(order)):
                    return
            for first, second in (lists, lists[::-1]):
                for i, j in by:
                    if first[i] & (1 << j) and not second[j] & (1 << i):
                        second[j] |= 1 << i
                        changed = True
            if not changed:
                break
        for k, order in enumerate(lists):
            for i, j in combinations(range(n), 2):
                if order[i] & (1 << j) or order[j] & (1 << i):
                    continue
                for x, y in [(i, j), (j, i)]:
                    updated = [line[:] for line in lists]
                    updated[k][x] |= 1 << y
                    yield from branch(updated)
                return
        yield tuple(''.join(sorted(STAGES, key=lambda v: -line[idx(v)].bit_count()))
                    for line in lists)

    yield from branch([starts[:], starts[:]])


def plane(first, second):
    return set(combinations(first, 2)).intersection(combinations(second, 2))


def bounded(maps):
    for i, j in product(STAGES, repeat=2):
        if i == j or (i, j) in maps or (j, i) in maps:
            continue
        if any(((i, t) in maps and (j, t) in maps) or
               ((t, i) in maps and (t, j) in maps) for t in STAGES):
            yield i, j


def layout(keep):
    maps = game()
    starts = [x for x in FIRST if all(y != x for _, y in maps)]
    if keep:
        rank = {x: 7 - min(i for i, m in enumerate(starts, 1) if x == m or (m, x) in maps)
                for x in STAGES}
        for y in 'aLH':
            maps['m', y] = [maps['l', y][0]]
    else:
        rank = {x: 2 if x in 'mUV' else 1 for x in STAGES}
    grades = {x: (FIRST.index(x), SECOND.index(x), rank[x]) for x in STAGES}
    sizes = dict(zip('wlnrqm', [1, 3, 1, 3, 1, 1]))
    sizes.update(W=3, Q=3, a=2, b=2, L=2, R=2, H=5, U=2, V=2)
    data = {'levels': [[grades[x], [[i] for i in range(sizes[x])]] for x in STAGES],
            'arrows': [[grades[x], grades[y], image] for (x, y), image in maps.items()]}
    return grades, maps, data


class ForcedMinima(unittest.TestCase):
    def test_interval_preserving_planes(self):
        old = game()
        pairs = plane(FIRST, SECOND)
        self.assertEqual(len(old), 31)
        self.assertEqual(pairs, set(old) | {('m', t) for t in 'abnLRH'})
        for x, y in old:
            for z in STAGES:
                self.assertEqual((x, z) in pairs and (z, y) in pairs,
                                 (x, z) in old and (z, y) in old)
        forbidden = set(bounded(old))
        self.assertEqual(len(forbidden), 112)
        self.assertCountEqual(sweep(old, forbidden), [(FIRST, SECOND), (SECOND, FIRST)])
        minima = set(STAGES) - {y for x, y in old}
        self.assertEqual(minima, set('wlmnrq'))
        for t, other in zip('anb', 'lnr'):
            self.assertEqual({s for s in minima if s == t or (s, t) in pairs}, {'m', other})

    def test_marker_obstruction(self):
        old = game()
        forbidden = set(projection(old))
        self.assertEqual(len(forbidden), 100)
        layouts = list(sweep(old, forbidden))
        self.assertEqual(len(set(layouts)), 32)
        for first, second in layouts:
            pairs = plane(first, second)
            self.assertTrue(set(old) <= pairs)
            self.assertTrue(forbidden.isdisjoint(pairs))
            self.assertTrue({('m', t) for t in 'abnLRH'} <= pairs)
        self.assertTrue(set(old['a', 'L']).isdisjoint(old['n', 'L']))

    def test_three_axis_games(self):
        for keep in [False, True]:
            grades, maps, data = layout(keep)
            extra = {('m', y) for y in 'aLH'} if keep else set()
            expected = set(game()) | extra
            self.assertEqual(set(maps), expected)
            self.assertEqual({(x, y) for x, y in plane(FIRST, SECOND)
                              if grades[x][2] <= grades[y][2]}, expected)
            board = compile_board(data)
            # Every allowable pair has to give exactly one transport of an outcome.
            names = {g: x for x, g in grades.items()}
            nodes = [(names[v['grade']], v['face'][0]) for v in board['controls']]
            self.assertEqual(len(nodes), 33)
            actual = {(nodes[i], nodes[j]) for i, j in board['allowed_pairs']}
            self.assertEqual(actual, {((x, i), (y, j)) for (x, y), f in maps.items()
                                      for i, j in enumerate(f)})


if __name__ == '__main__':
    unittest.main()
