"""Replay V_m via cyclic cuts and elementary moves, checking both costs."""
from collections import Counter
import unittest

if __package__:
    from .test_band_loops import puzzle
else:
    from test_band_loops import puzzle


def follow(order, crossings):
    """Each event names (upper cord, lower cord), both currently adjacent."""
    row = list(order)
    for u, v in crossings:
        i, j = row.index(u), row.index(v)
        assert abs(i - j) == 1
        row[i], row[j] = row[j], row[i]
    return row


class Cyclic:
    def __init__(self, row, events):
        self.row, self.events = row, events[:]
        self.base = self.peak = len(events)
        self.count = Counter()
        assert follow(row, events) == row

    def recut(self, n):
        self.row = follow(self.row, self.events[:n])
        self.events = self.events[n:] + self.events[:n]
        assert follow(self.row, self.events) == self.row
        self.count['cut'] += 1

    def edit(self, at, kind, edge=None):
        n = dict(insert=0, cancel=2, commute=2, triangle=3)[kind]
        old = self.events[at:at+n]
        assert 0 <= at <= len(self.events) and len(old) == n
        if kind == 'insert':
            new = [edge, edge]
        elif kind == 'cancel':
            assert old[0] == old[1]
            new = []
        elif kind == 'commute':
            assert set(old[0]).isdisjoint(old[1])
            new = old[::-1]
        else:
            # Three pairwise crossings, with a strict top-to-bottom order.
            cords = {x for pair in old for x in pair}
            assert len(cords) == 3 and len(set(map(frozenset, old))) == 3
            assert sorted(Counter(x for x, _ in old).values()) == [1, 2]
            new = old[::-1]
        start = follow(self.row, self.events[:at])
        assert follow(start, old) == follow(start, new)
        self.events[at:at+n] = new
        self.peak = max(self.peak, len(self.events))
        self.count[kind] += 1

    def arrange(self, target):
        assert Counter(target) == Counter(self.events)
        for i, edge in enumerate(target):
            j = self.events.index(edge, i)
            while j > i:
                self.edit(j-1, 'commute')
                j -= 1
        assert self.events == target

    def circulate(self, upper, lower):
        self.edit(0, 'insert', (upper, lower))
        i = 1
        while i+1 < len(self.events):
            assert self.events[i] == (upper, lower)
            if {upper, lower}.isdisjoint(self.events[i+1]):
                self.edit(i, 'commute')
                i += 1
            else:
                self.edit(i, 'triangle')
                i += 2
        self.recut(1)
        self.edit(len(self.events)-2, 'cancel')
        assert len(self.events) == self.base

    def undo(self, start, length):
        for i in reversed(range(start, start+length)):
            self.edit(i, 'cancel')


def solve(m):
    (a, p, q, b), initial = puzzle(m)
    replay = Cyclic(a+p+q+b, initial)
    square = m*m
    replay.recut(square)
    w = p+b

    def passes():
        for j, travelers in enumerate((q, a, a, q)*2):
            right = j % 4 < 2
            for t in (travelers[::-1] if right else travelers):
                for x in (w if right else w[::-1]):
                    # First Q round over P, second Q round under P.
                    # A goes above B on passes 1 and 6 (zero based).
                    above = (x in p and t in q and j < 4) or (
                        x in b and (t in q or j in (1, 6)))
                    yield (t, x) if above else (x, t)

    replay.arrange(list(passes()))
    for y in b:
        for x in reversed(p):
            i = w.index(x)
            assert w[i+1] == y
            replay.circulate(x, y)
            w[i:i+2] = [y, x]
            assert replay.row == a+q+w
            assert replay.events == list(passes())
    assert w == b+p

    # Split each pass into its two bundle blocks. Put the cyclic Q turn last.
    blocks = []
    for j in range(8):
        row = replay.events[j*2*square:(j+1)*2*square]
        for bundle in ((b, p) if j % 4 < 2 else (p, b)):
            blocks.extend(edge for edge in row if set(edge).intersection(bundle))
    replay.arrange(blocks)
    replay.recut(square)
    for k in (14, 10, 6, 2):
        replay.undo(k*square, square)

    # Only A/B and P/Q events remain. Separate these disjoint subwords.
    ab = [e for e in replay.events if set(e) <= set(a+b)]
    pq = [e for e in replay.events if set(e) <= set(p+q)]
    assert len(ab) == len(pq) == 4*square
    replay.arrange(ab+pq)
    replay.undo(len(ab), square)
    replay.undo(len(ab), square)
    replay.undo(0, 2*square)
    assert not replay.events
    return replay


class BandPeak(unittest.TestCase):
    def test_solution(self):
        for m in range(1, 7):
            with self.subTest(m=m):
                replay = solve(m)
                self.assertEqual(replay.base, 16*m*m)
                self.assertEqual(replay.peak-replay.base, 2)
                self.assertEqual(replay.count['insert'], m*m)
                self.assertEqual(replay.count['triangle'], 8*m**3)
                self.assertEqual(replay.count['cancel'], 9*m*m)

    def test_cyclic_over_order_fails(self):
        bad = [(0, 1), (2, 0), (1, 2)]
        replay = Cyclic([0, 1, 2], bad + bad[::-1])
        with self.assertRaises(AssertionError):
            replay.edit(0, 'triangle')


if __name__ == '__main__':
    unittest.main()
