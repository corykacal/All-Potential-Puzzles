"""Fixed-cut lower bounds and unequal-band replay for research/words/band_locked.md."""
from collections import Counter
from itertools import product
import unittest

if __package__:
    from .test_band_loops import Replay, clasp, cross, puzzle
else:
    from test_band_loops import Replay, clasp, cross, puzzle


def read(word):
    """Same event appears synchronously on the two cord stacks.

    A pop exposes their tops as they were before the push. Each action
    is an involution and actions on disjoint pairs commute.
    """
    stacks = [[] for _ in range(4)]
    for event in word:
        x, y = event
        a, b = stacks[x], stacks[y]
        if a and b and a[-1] == b[-1] == event:
            a.pop()
            b.pop()
        else:
            a.append(event)
            b.append(event)
    return tuple(map(tuple, stacks))


def commutations(start):
    words = [tuple(start)]
    seen = set(words)
    for word in words:
        yield word
        for i in range(len(word)-1):
            a, b = word[i:i+2]
            if set(a).isdisjoint(b):
                new = word[:i] + (b, a) + word[i+2:]
                if new not in seen:
                    words.append(new)
                    seen.add(new)


def order_layers(n, limit):
    """List orders by inversion count. Each unsorted order has a descent."""
    layer = {tuple(range(n))}
    for cost in range(limit+1):
        yield cost, layer
        if cost < limit:
            layer = {order[:i] + (b, a) + order[i+2:]
                     for order in layer
                     for i, (a, b) in enumerate(zip(order, order[1:]))
                     if a < b}


def bands(sizes):
    groups = []
    offset = 0
    for n in sizes:
        groups.append(list(range(offset, offset+n)))
        offset += n
    return groups


def start(groups):
    a, p, q, b = groups
    k, t = clasp(p, q), clasp(a, b)
    g = cross(a, p, False) + cross(q, b)
    h = g + t + g[::-1]
    return k + h + k[::-1] + h[::-1]


class Lift(Replay):
    """Check each move on both a normalized switch and the actual V word."""

    def __init__(self, groups, dual, mirror):
        self.actual = Replay(sum(groups, []), start(groups), 0)
        a, p, q, b = groups
        if dual:
            a, p, q, b = p, a, b, q
        if mirror:
            a, p, q, b = (v[::-1] for v in (b, q, p, a))
        self.groups = a, p, q, b
        self.dual, self.mirror = dual, mirror
        self.upper = set(p+q)
        k, t = clasp(p, q), clasp(a, b)
        g = cross(a, p, False) + cross(q, b)
        core = k + g + t + g[::-1] + k[::-1]
        if dual:
            super().__init__(p+a+b+q, t[::-1] + g[::-1] + core + g, 0)
        else:
            super().__init__(a+p+q+b, core + g + t[::-1] + g[::-1], 0)
        self.actual.arrange(0, self.translate(self.word))

    def translate(self, word):
        # A dual switch has lower travelers and an inverted inner clasp.
        # A horizontal reflection inverts both normalized clasps.
        out = []
        for x, y in word:
            count = (x in self.upper) + (y in self.upper)
            flip = (self.mirror ^ self.dual, self.dual, self.mirror)[count]
            out.append((y, x) if flip else (x, y))
        return out

    def change(self, i, before, after, tag):
        self.actual.change(i, self.translate(before), self.translate(after), tag)
        super().change(i, before, after, tag)


def replay(sizes, dual, mirror):
    run = Lift(bands(sizes), dual, mirror)
    a, p, q, b = run.groups
    k, t = clasp(p, q), clasp(a, b)
    e, f = cross(a, p, False), cross(q, b)
    outer, full = cross(p, b), cross(p+q, b)
    offset = len(t)+len(e)+len(f) if dual else 0
    for j in reversed(range(len(p))):
        before = cross(a, p[:j], False) + cross(p[j+1:]+q, b)
        leg = cross(a, [p[j]], False)
        run.arrange(offset+len(k), before + leg + t + leg[::-1] + before[::-1])
        run.switch(offset+len(k)+len(before), p[j], a, b)
    run.arrange(offset+len(k), full + t + full[::-1])
    for j, y in enumerate(b):
        run.through(offset+len(p+q)*j, k, cross(p+q, [y]))
    mid = offset+len(full)
    run.arrange(mid, t + k)
    for j, y in enumerate(reversed(b)):
        run.through(mid+len(t)+len(p+q)*j, k, cross(p+q, [y])[::-1])
    run.erase(mid+len(t)+len(full), k)
    run.arrange(mid+len(t), outer[::-1] + f[::-1] + f + e)
    run.erase(mid+len(t)+len(outer), f[::-1])
    if dual:
        run.arrange(len(t), e[::-1] + f[::-1] + f + outer)
        run.erase(len(t)+len(e), f[::-1])
        parts = [cross([x], a+b) for x in reversed(p)]
        sweep = sum(parts, [])
        run.arrange(len(t), sweep + t + sweep[::-1])
        for j, part in enumerate(parts):
            run.through(j*len(a+b), t[::-1], part)
        run.erase(len(sweep), t[::-1])
        run.erase(0, sweep)
    else:
        sweep = cross(a+b, p, False)
        run.arrange(mid+len(t), sweep)
        for j, x in enumerate(p):
            run.through(mid+len(a+b)*j, t, cross(a+b, [x], False))
        run.erase(mid+len(sweep), t)
        run.arrange(0, f + outer + outer[::-1] + e)
        run.erase(len(f), outer)
        run.arrange(0, e + f)
        run.erase(0, e + f)
    assert not run.word and not run.actual.word
    return run.actual


def cases():
    yield from product(range(1, 4), repeat=4)
    yield (1, 2, 5, 2)
    yield (4, 2, 3, 1)


class Locked(unittest.TestCase):
    def test_saturated_distances(self):
        # Each inversion at a horizontal slice needs two crossings in the
        # pure diagram, one before the slice and one after.
        for m in range(1, 7):
            far, near = set(), set()
            for cost, orders in order_layers(2*m, m):
                for order in orders:
                    inv = {(a, b) for i, b in enumerate(order)
                           for a in order[i+1:] if a < b}
                    self.assertEqual(len(inv), cost)
                    for a, b in inv:
                        self.assertLessEqual(b-a, cost)
                        if b-a == m:
                            far.add((a, b))
                        if b-a == m-1 and cost < m:
                            near.add((a, b))
            self.assertEqual(far, {(i, i+m) for i in range(m)})
            if m > 1:
                self.assertEqual(near, {(i, i+m-1) for i in range(m+1)})

    def test_every_possible_first_deficit(self):
        expected = read(puzzle(1)[1])
        for sizes in [*cases(), *((m,)*4 for m in range(4, 17))]:
            a, p, q, b = groups = bands(sizes)
            word = start(groups)
            u, v = a+q, p+b
            self.assertEqual(Counter(tuple(sorted(pair)) for pair in word),
                             Counter({tuple(sorted(pair)): 4
                                      for pair in product(u, v)}))
            for x, y in product(u, v):
                chosen = []
                for z, side, first in ((x, u, a), (y, v, p)):
                    i = side.index(z)
                    j = len(side)-1 if z in first else 0
                    self.assertGreaterEqual(abs(j-i), min(sizes))
                    chosen.extend((z, side[j]))
                index = {z: i for i, z in enumerate(sorted(chosen))}
                self.assertTrue(all(len(set(group) & set(chosen)) == 1
                                    for group in groups))
                sub = [(index[r], index[s]) for r, s in word
                       if r in index and s in index]
                self.assertEqual(len(sub), 16)
                self.assertEqual(read(sub), expected)

    def test_stack_obstruction(self):
        small = puzzle(1)[1]
        target = read(small)
        for cord, stack in enumerate(target):
            others = Counter(x for event in stack for x in event if x != cord)
            self.assertEqual(others, Counter({x: 4 for x in range(4)
                                              if x % 2 != cord % 2}))
        # Overestimate legality. Try every orientation even if the pair
        # is nonadjacent at the chosen gap, then try a nested pair too.
        edges = [(x, y) for x in range(4) for y in range(4) if x % 2 != y % 2]
        for word in commutations(small):
            self.assertEqual(read(word), target)
            for i in range(len(word)+1):
                for e, f in product(edges, repeat=2):
                    test = word[:i] + (e, f, f, e) + word[i:]
                    self.assertEqual(read(test), target)

    def test_unequal_switches(self):
        for sizes in cases():
            peaks, totals = [], []
            for dual, mirror in product((False, True), repeat=2):
                a, p, q, b = sizes
                if dual:
                    a, p, q, b = p, a, b, q
                if mirror:
                    a, p, q, b = b, q, p, a
                actual = replay(sizes, dual, mirror)
                self.assertEqual(actual.base, 4*(a+q)*(p+b))
                self.assertEqual(actual.peak-actual.base,
                                 2*(b+(p-1)*max(b-a, 0)))
                self.assertEqual(actual.count['insert'], p*b)
                self.assertEqual(actual.count['triangle'], 4*p*b*(a+q))
                peaks.append(actual.peak-actual.base)
                totals.append(actual.count['insert'])
            a, p, q, b = sizes
            self.assertEqual(min(peaks), 2*min(sizes))
            self.assertEqual(min(totals), min(a*q, p*b))


if __name__ == '__main__':
    unittest.main()
