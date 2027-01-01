"""Count optimal Bypass scripts by inverse costs and by parenthesis words."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb
import unittest

if __package__:
    from .tilt_corner import bypass
else:
    from tilt_corner import bypass


@lru_cache(None)
def dyck(pairs, colored=False):
    """Opening x may become X only on excursions from height zero."""
    if not pairs:
        return ('',)
    return tuple(first+inside+'Y'+rest
                 for first in ('xX' if colored else 'x')
                 for i in range(pairs)
                 for inside in dyck(i)
                 for rest in dyck(pairs-i-1, colored))


def schedules(h, k):
    m, K = h-1, k+1
    l, odd = divmod(m, 2)
    if h >= k+3:
        for prefix in dyck(K):
            yield prefix+'X'*K
    if h <= k+3:
        for j in range(l+1 if odd else 1):
            for early in dyck(j):
                for later in dyck(l-j, True):
                    word = early+'Y'*odd+later+'XY'*k+'X'
                    if (h, k, word) != (3, 0, 'xYX'):
                        yield word


def expected(h, k):
    K = k+1
    short = comb(2*K, K)//(K+1) if h >= k+3 else 0
    long = comb(h-1, (h-1)//2) if h <= k+3 else 0
    return short+long-int(h == 3 and k == 0)


def transition_table(h):
    cells, goal = bypass(h)
    points = sorted(cells)
    ids = {p: i for i, p in enumerate(points)}

    def slide(point, dx, dy):
        x, y = point
        while (x+dx, y+dy) in cells:
            x, y = x+dx, y+dy
        return ids[x, y]

    moves = {c: [slide(p, dx, dy) for p in points]
             for c, (dx, dy) in zip('XYxy', [(1, 0), (0, 1), (-1, 0), (0, -1)])}
    return moves, ids[goal]


def inverse_prices(h, k):
    """Group suffixes by their minimum deletions to fail at each cell."""
    moves, goal = transition_table(h)

    def prepend(row, move):
        return tuple(min(row[i]+1, row[j]) for i, j in enumerate(move))

    initial = tuple(k+1 if p == goal else 0 for p in range(len(moves['X'])))
    target = (k+1,)*len(initial)
    level = {initial: 1}
    for length in range(3*(k+1)+1):
        if target in level:
            break
        nxt = defaultdict(int)
        for row, count in level.items():
            for move in moves.values():
                nxt[prepend(row, move)] += count
        level = nxt
    else:
        raise AssertionError('No solution within the repetition bound')

    words = list(schedules(h, k))
    assert len(words) == len(set(words))
    assert len(words) == level[target]
    for w in words:
        assert len(w) == length
        row = initial
        for c in reversed(w):
            row = prepend(row, moves[c])
        assert row == target, (h, k, w)
    return length, level[target]


class Counts(unittest.TestCase):
    def test_removing_upward_moves(self):
        for h in range(3, 7):
            moves, goal = transition_table(h)
            ordinary = 'Y'*((h-1) % 2)+'XY'*((h-1)//2)+'X'

            def wins(word):
                states = set(range(len(moves['X'])))
                for c in word:
                    states = {moves[c][p] for p in states}
                return states == {goal}

            for n in range(8):
                for letters in product(moves, repeat=n):
                    word = ''.join(letters)
                    projected = word.replace('y', '')
                    stream = iter(projected)
                    criterion = (projected.rstrip('Y').endswith('X') and
                                 ('xY' in projected or all(a in stream for a in ordinary)))
                    self.assertEqual(criterion, wins(projected))
                    if wins(word):
                        self.assertTrue(criterion)

    def test_optima(self):
        for h in range(3, 9):
            for k in range(6):
                got = inverse_prices(h, k)
                self.assertEqual(got, (min(3*(k+1), h+2*k), expected(h, k)), (h, k))

    def test_formulas(self):
        for h in range(3, 16):
            for k in (0, max(0, h-4), h-3, h+2):
                if h >= k+3 and k >= 9:
                    continue
                self.assertEqual(sum(1 for _ in schedules(h, k)), expected(h, k))


if __name__ == '__main__':
    unittest.main()
