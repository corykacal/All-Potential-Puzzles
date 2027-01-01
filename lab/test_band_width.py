"""Intermediate widths. Replay the equal detour and inverse-pair parking."""
import unittest

if __package__:
    from .test_band_loops import Replay, clasp, cross, endpoint, puzzle
    from .test_band_locked import bands, start
else:
    from test_band_loops import Replay, clasp, cross, endpoint, puzzle
    from test_band_locked import bands, start


class Reserve:
    """Maintain an actual word with idle inverse pairs parked at its start.

    A generator in the event convention records the physical overstrand
    first, so a cancelling pair consists of two copies of one event.
    """
    def __init__(self, order, word, demand):
        self.order = order
        self.home = tuple(order[:2])
        self.word = word[:]
        self.pairs = self.added = self.peak = self.shifts = 0
        self.demand = demand

    def align(self, i, row, target):
        """Translate an inverse pair to another pair via width <= 3 moves."""
        current = self.word[i]
        assert self.word[i+1] == current

        def index(pair):
            a, b = map(row.index, pair)
            assert abs(a-b) == 1
            return min(a, b)

        j, dest = index(current), index(target)
        while current != target:
            k = j + (j < dest) - (j > dest)
            new = target if k == dest else tuple(row[k:k+2])
            assert index(new) == k and abs(k-j)+2 <= 3
            self.word[i:i+2] = [new, new]
            self.shifts += 1
            current, j = new, k

    def translate(self, i, prefix, forward, target):
        row = self.order[:] if forward else endpoint(self.order, prefix)
        for event in prefix if forward else reversed(prefix):
            self.align(i, row, event)
            # Three identical records. The active pair changes from the
            # first two to the last two, or conversely, with no word edit.
            j = i + (2 if forward else -1)
            assert self.word[j] == event
            u, v = map(row.index, event)
            assert abs(u-v) == 1
            row[u], row[v] = row[v], row[u]
            i += 1 if forward else -1
        self.align(i, row, target)

    def change(self, i, before, after, tag):
        pos = 2*self.pairs + i
        assert self.word[pos:pos+len(before)] == before
        if tag == "insert":
            self.demand -= 1
            assert self.demand >= 0
            if self.pairs:
                prefix = self.word[2*self.pairs:pos]
                self.pairs -= 1
                self.translate(2*self.pairs, prefix, True, after[0])
            else:
                self.word[pos:pos] = after
                self.added += 1
        elif tag == "delete" and self.demand > self.pairs:
            self.translate(pos, self.word[2*self.pairs:pos], False, self.home)
            self.pairs += 1
        else:
            assert len(after) <= len(before)
            self.word[pos:pos+len(before)] = after
        self.peak = max(self.peak, len(self.word))


class WidthReplay(Replay):
    def __init__(self, groups, width):
        super().__init__(sum(groups, []), start(groups), width)
        a, p, _, b = groups
        self.half = min(len(b), (width-1)//2)
        assert 1 <= self.half <= len(b) <= len(a)
        self.reserve = Reserve(self.order, self.word, len(p)*(len(b)-self.half))

    def change(self, i, before, after, tag):
        super().change(i, before, after, tag)
        bank = self.reserve
        bank.change(i, before, after, tag)
        assert bank.word == [bank.home]*(2*bank.pairs) + self.word
        if tag not in ('swap', 'triangle'):
            assert endpoint(self.order, bank.word) == self.order

    def flank(self, at, x, near, right, mirror):
        """Push the traveler past a whole exchange of near and right."""
        left = cross(near, [x], False)
        body = cross(near, right, not mirror)
        trip = cross([x], right)
        n = len(left)+len(body)+len(trip)

        def offset(i, length):
            return at + (n-i-length if mirror else i)

        def arrange(i, target):
            self.arrange(offset(i, len(target)), target[::-1] if mirror else target)

        chunk = []
        for y in right:
            chunk.extend(cross(near, [y], not mirror) + [(x, y)])
        arrange(0, left + chunk)
        for j, y in enumerate(right):
            i = j*(1+len(near))
            row = cross(near, [y], not mirror)
            arrange(i, [e for pair in zip(left, row) for e in pair] + [(x, y)])
            for t in reversed(range(len(near))):
                ix = offset(i+2*t, 3)
                tri = self.word[ix:ix+3]
                self.change(ix, tri, tri[::-1], "triangle")
            arrange(i, [(x, y)] + row + left)
        arrange(0, trip + body + left)

    def switch(self, p, x, a, b):
        if len(b) > self.half:
            return super().switch(p, x, a, b)
        assert len(b) == self.half
        far, near = a[:len(b)], a[len(b):]
        left = cross(near, [x], False)
        first = cross(far, [x], False)
        right = cross([x], b)
        c = cross(near, b)
        d = cross(near, b, False)[::-1]
        small = clasp(far, b)
        old = first + small + first[::-1]
        new = right + small + right[::-1]
        self.arrange(p, left + c + old + d + left[::-1])
        self.change(p + len(left) + len(c), old, new, x)
        self.flank(p, x, near, b, False)
        j = p+len(left)+len(c)+len(right)+len(small)
        self.flank(j, x, near, b, True)
        middle = p+len(right)+len(c)
        self.arrange(middle, left + left[::-1] + small)
        self.erase(middle, left)
        self.arrange(p, right + clasp(a, b) + right[::-1])


def solve(sizes, k):
    """Run the first orientation of the outer sweeps with the new switch."""
    a, p, q, b = groups = bands(sizes)
    run = WidthReplay(groups, k)
    upper, lower = clasp(p, q), clasp(a, b)
    e, f = cross(a, p, False), cross(q, b)
    outer, full = cross(p, b), cross(p+q, b)
    for j in reversed(range(len(p))):
        before = cross(a, p[:j], False) + cross(p[j+1:]+q, b)
        leg = cross(a, [p[j]], False)
        run.arrange(len(upper), before + leg + lower + leg[::-1] + before[::-1])
        run.switch(len(upper) + len(before), p[j], a, b)
    run.arrange(len(upper), full + lower + full[::-1])
    for j, y in enumerate(b):
        run.through(len(p+q)*j, upper, cross(p+q, [y]))
    run.arrange(len(full), lower + upper)
    for j, y in enumerate(reversed(b)):
        run.through(len(full) + len(lower) + len(p+q)*j, upper, cross(p+q, [y])[::-1])
    run.erase(2*len(full) + len(lower), upper)
    run.arrange(len(full) + len(lower), outer[::-1] + f[::-1] + f + e)
    run.erase(len(full) + len(lower) + len(outer), f[::-1])
    run.arrange(len(full) + len(lower), cross(a+b, p, False))
    for j, x in enumerate(p):
        run.through(len(full) + len(a+b)*j, lower, cross(a+b, [x], False))
    run.erase(len(full) + len(p)*len(a+b), lower)
    run.arrange(0, f + outer + outer[::-1] + e)
    run.erase(len(f), outer)
    run.arrange(0, e + f)
    run.erase(0, e + f)
    assert not run.word and not run.reserve.word
    assert run.reserve.demand == 0
    return run


def triple_walks(starts, depth):
    """Enumerate three-strand words avoiding contact of labels 1 and 2.

    The two matrices [[1,1],[0,1]], [[1,0],[-1,1]] satisfy aba=bab.
    Matrix and exponent agreement is a necessary equality check.
    """
    by_image = {}
    todo = [(starts, (1, 0, 0, 1), 0, (), 0)]
    while todo:
        row, matrix, exponent, reduced, n = todo.pop()
        key = row, matrix, exponent
        assert by_image.setdefault(key, reduced) == reduced
        if n == depth:
            continue
        a, b, c, d = matrix
        for j in range(2):
            x, y = row[j:j+2]
            if x and y:
                continue
            updated = row[:j]+(y, x)+row[j+2:]
            for s in (-1, 1):
                result = (a, b+s*a, c, d+s*c) if j == 0 else (a-s*b, b, c-s*d, d)
                e = (x, y) if s == 1 else (y, x)
                record = reduced[:-1] if reduced and reduced[-1] == e else reduced+(e,)
                todo.append((updated, result, exponent+s, record, n+1))
    return len(by_image)


class BandWidth(unittest.TestCase):
    def test_all_fixed_windows(self):
        for m in range(1, 7):
            for k in range(3, 2*m+2):
                with self.subTest(m=m, k=k):
                    r = solve((m,)*4, k)
                    h = m-(k-1)//2
                    self.assertEqual(r.reserve.peak-r.base, 2*h)
                    self.assertEqual(r.reserve.added, h)
                    self.assertEqual(r.count["insert"], m*h)
                    self.assertEqual(r.count["slide"], m)
                    self.assertEqual(r.count["triangle"], 6*m**3 + 2*m*h*(2*m-h))

    def test_unequal_switches(self):
        for widths in [(3, 2, 4, 2), (5, 4, 3, 3), (4, 3, 3, 2), (5, 1, 1, 1)]:
            _, p, _, b = widths
            for k in range(3, 2*b+3):
                with self.subTest(widths=widths, k=k):
                    played = solve(widths, k)
                    surplus = max(0, b-(k-1)//2)
                    self.assertEqual(played.reserve.added, surplus)
                    self.assertEqual(played.reserve.peak-played.base, 2*surplus)
                    self.assertEqual(played.count["slide"], p)

    def test_three_strand_records(self):
        for row in [(0, 1, 2), (1, 0, 2), (1, 2, 0)]:
            self.assertGreater(triple_walks(row, 9), 100)

    def test_survivors(self):
        # Signs on one retained pair, not signs of total winding.
        _, v = puzzle(1)
        row = list(range(4))
        visits = [[] for _ in row]
        for u, w in v:
            i, j = row.index(u), row.index(w)
            sign = 1 if i < j else -1
            visits[u].append((w, sign))
            visits[w].append((u, sign))
            row[i], row[j] = row[j], row[i]
        for x in row:
            for y in row:
                if (x-y) % 2 == 0:
                    continue
                bound = 4 if x+y == 3 else 2
                for i in range(len(visits[x])):
                    total = 0
                    for j, (partner, s) in enumerate(visits[x][i:], 1):
                        if partner != y:
                            break
                        total += s
                        self.assertGreaterEqual(4-j+abs(total), bound)

    def test_charging_inequalities(self):
        for m in range(2, 51):
            for h in range(m-1):
                r = m-h
                k = 2*r  # largest putative support at this budget
                self.assertGreater(2*m-h, k-1)
                for d in range(1, r):
                    # Farthest d+1 labels from x, and y of depth >= d-1.
                    dist_x, dist_y = m-d, m+d-1
                    self.assertGreater(dist_x, h)
                    self.assertGreater(dist_y, h)
                    self.assertGreater(dist_x + dist_y + 2 - h, k)
                    self.assertLessEqual(d+1+h, m)


if __name__ == "__main__":
    unittest.main()
