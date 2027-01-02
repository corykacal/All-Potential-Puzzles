"""Exact component counts on small height diagrams with cyclic seam groups.

A signed edge number specifies direction. Each visit to a seam with a hole
has its own integer. Partitions encode all integers with no winding cutoff.
See research/spaces/single_meter.md for the geometric hypotheses and proof.
"""

from copy import copy
from fractions import Fraction
from math import gcd, inf, lcm
import unittest


def compose(first, second):
    """Glue partitions. Label zero denotes the common unconstrained block."""
    source, middle = first
    junction, target = second
    assert len(middle) == len(junction)
    # Keep positive names on the left and negate the positive right names.
    parent = {x: x for x in (0, *source, *middle, *(-x for x in junction + target))}

    def find(x):
        while x != parent[x]:
            x = parent[x]
        return x

    for a, b in zip(middle, junction):
        parent[find(a)] = find(-b)
    names = {find(0): 0}

    def project(xs):
        return tuple(names.setdefault(find(x), len(names)) for x in xs)

    return project(source), project(-x for x in target)


class Meter:
    """Edges are (low vertex, high vertex, height gap, generator image pairs)."""

    def __init__(self, start, finish, holes, edges, cap):
        if cap < 0:
            raise ValueError("negative budget")
        self.start, self.finish, self.holes, self.cap = start, finish, set(holes), cap
        self.edges = {}
        for i, (a, b, gap, images) in enumerate(edges, 1):
            images = tuple(images)
            assert gap > 0 and a != b
            assert all(x in (0, 1) and y in (0, 1) and
                       (not x or a in self.holes) and (not y or b in self.holes) for x, y in images)
            self.edges[i] = a, b, gap, images
            self.edges[-i] = b, a, gap, tuple((y, x) for x, y in images)

    def walks(self):
        stack = [(self.start, (), 0)]
        while stack:
            v, word, cost = stack.pop()
            if v == self.finish:
                yield word
            for i, (a, b, gap, _) in self.edges.items():
                if a == v and cost + gap <= self.cap:
                    stack.append((b, word + (i,), cost + gap))

    def steps(self, word):
        visits = [self.start] + [self.edges[i][1] for i in word]
        price = sum(self.edges[i][2] for i in word)
        marked = (j for j, v in enumerate(visits) if v in self.holes)
        slots = {j: k for k, j in enumerate(marked, 1)}
        labels = tuple(slots.values())
        for j, i in enumerate(word):
            for x, y in self.edges[i][3]:
                if not (x or y):
                    continue
                active = {slots[j + k] for k, bit in enumerate((x, y)) if bit}
                shared = min(active) if x and y else 0
                part = tuple(shared if s in active else s for s in labels)
                yield word, (part, part)
            if j + 1 < len(word) and word[j+1] == -i:
                # Merge the outer visits. The isolated middle slot must be zero.
                before = tuple(slots[j if k == j + 2 else k] for k in slots)
                after = tuple(s for k, s in slots.items() if k not in (j + 1, j + 2))
                yield word[:j] + word[j+2:], (before, after)
        for j, v in enumerate(visits):
            for i, (a, b, gap, _) in self.edges.items():
                if v == a and price + 2 * gap <= self.cap:
                    split = tuple(s for k, s in slots.items() if k <= j)
                    if b in self.holes:
                        split += (len(slots) + 1,)
                    split += tuple(s for k, s in slots.items() if k >= j)
                    yield word[:j] + (i, -i) + word[j:], (labels, split)

    def relations(self, word):
        """All reachable partitions from a fixed starting walk, including identity."""
        n = int(self.start in self.holes) + sum(self.edges[i][1] in self.holes for i in word)
        slots = tuple(range(1, n + 1))
        stack = [(word, (slots, slots))]
        seen = set(stack)
        while stack:
            current, part = stack.pop()
            yield current, part
            for after, step in self.steps(current):
                nxt = after, compose(part, step)
                if nxt not in seen:
                    stack.append(nxt)
                    seen.add(nxt)

    def count(self, earlier=None):
        """Count image components from an optional earlier budget to this cap."""
        source_meter = copy(self)
        if earlier is not None:
            if not 0 <= earlier <= self.cap:
                raise ValueError("expected a nonnegative earlier cap")
            source_meter.cap = earlier
        reduced = set()
        for word in source_meter.walks():
            if not any(not any(source) for _, (source, _) in self.relations(word)):
                return inf
            simple = []
            for i in word:
                if simple and simple[-1] == -i:
                    simple.pop()
                else:
                    simple.append(i)
            reduced.add(tuple(simple))
        return len(reduced)

    def equivalent(self, word, source, target_word, target):
        """Test two walks decorated by integer tuples at their annular visits."""
        for walk, values in ((word, source), (target_word, target)):
            here, cost = self.start, 0
            size = int(here in self.holes)
            for i in walk:
                a, b, gap, _ = self.edges[i]
                if here != a:
                    raise ValueError("broken walk")
                here = b
                cost += gap
                size += int(b in self.holes)
            if (here != self.finish or cost > self.cap or len(values) != size
                    or any(not isinstance(x, int) for x in values)):
                raise ValueError("expected an affordable complete walk and one winding per hole visit")
        for after, (left, right) in self.relations(word):
            if after != target_word:
                continue
            balance = {}
            for block, amount in zip(left + right, tuple(source) + tuple(-x for x in target)):
                if block:
                    balance[block] = balance.get(block, 0) + amount
            if not any(balance.values()):
                return True
        return False

    def merger_price(self, word, source, target_word, target):
        """Least cap on this diagram, independent of the current cap. Use int or Fraction."""
        probe = copy(self)
        costs = [sum(self.edges[i][2] for i in w) for w in (word, target_word)]
        lengths = [edge[2] for i, edge in self.edges.items() if i > 0]
        denominator = lcm(*(x.denominator for x in lengths))
        step = Fraction(gcd(*(int(x * denominator) for x in lengths)) or 1, denominator)
        probe.cap = max(costs)
        limit = probe.cap + 2 * len(self.holes) * max(lengths, default=0)
        while probe.cap <= limit:
            if probe.equivalent(word, source, target_word, target):
                return probe.cap
            probe.cap += step
        return inf


def twin_caps(cap):
    # Two disjoint upper annuli, each accessible by a narrow shaft from a disk.
    return Meter("floor", "floor", {"a", "b"}, [
        ("floor", "a", 3, ()), ("floor", "b", 3, ()),
        ("a", "top A", 1, ((1, 0),)), ("b", "top B", 1, ((1, 0),))
    ], cap)


class OneMeter(unittest.TestCase):
    def test_partitions(self):
        merge = ((1, 1), (1,))
        split = ((1,), (1, 1))
        self.assertEqual(compose(merge, split), ((1, 1), (1, 1)))
        self.assertEqual(compose(split, merge), ((1,), (1,)))
        self.assertEqual(compose(split, ((0, 1), (0, 1))), ((0,), (0, 0)))
        # A zero middle visit can receive and later return arbitrary windings.
        self.assertEqual(compose(((1,), (1, 2)), ((1, 2), (1,))), ((1,), (1,)))

    def test_parallel_roofs(self):
        edges = [("s", "low", 1, ()), ("f", "low", 1, ()),
                 ("s", "high", 2, ()), ("f", "high", 2, ())]
        self.assertEqual([Meter("s", "f", (), edges, cap).count() for cap in range(9)],
                         [0, 0, 1, 1, 2, 2, 2, 2, 3])

    def test_two_caps(self):
        self.assertEqual([twin_caps(c).count() for c in (0, 5, 6, 7, 8, 11, 12, 13, 14)],
                         [1, 1, inf, inf, 1, 1, inf, inf, 1])
        self.assertFalse(any(not any(src) for _, (src, _) in
                             twin_caps(12).relations((1, -1, 2, -2))))
        self.assertTrue(any(not any(src) for _, (src, _) in
                            twin_caps(12).relations((1, -1, 1, -1))))
        for cap in (12, 14):
            self.assertEqual(twin_caps(cap).equivalent((1, -1, 2, -2),
                             (10**50, -1), (), ()), cap == 14)
            self.assertTrue(twin_caps(cap).equivalent((1, -1, 1, -1),
                            (10**50, -1), (), ()))

    def test_what_each_hole_sees(self):
        def bridge(images):
            return Meter("s", "f", {"s", "f"}, [("s", "f", 1, images)], 1).count()

        self.assertEqual(bridge([(1, 1)]), inf)
        self.assertEqual(bridge([(1, 0), (0, 1)]), 1)
        self.assertEqual(bridge([(1, 1), (1, 0)]), 1)
        self.assertEqual(bridge([(1, 0)]), inf)

    def test_sharp_extra_travel(self):
        for n in range(1, 5):
            edges = [(i, i+1, 3, ((1, int(i+1 < n)),)) for i in range(n)]
            for cap in (6*n-1, 6*n):
                meter = Meter(0, 0, range(n), edges, cap)
                self.assertEqual(meter.equivalent((), (100,), (), (-1,)), cap == 6*n)
        for cap in (0, 1):
            meter = Meter(0, 0, {0}, [(0, 1, 1, ((1, 0),))], cap)
            with self.assertRaises(ValueError):
                meter.equivalent((1, -1), (1, 2), (), (0,))

    def test_exact_price(self):
        meter = twin_caps(0)
        self.assertEqual(meter.merger_price((1, -1, 2, -2), (3, 2), (), ()), 14)
        self.assertEqual(meter.cap, 0)
        capped = Meter("a", "a", {"a"}, [("a", "b", Fraction(4, 3), ((1, 0),))], 0)
        self.assertEqual(capped.merger_price((), (7,), (), (1,)), Fraction(8, 3))
        uncapped = Meter("a", "a", {"a"}, [], 0)
        self.assertEqual(uncapped.merger_price((), (7,), (), (1,)), inf)

    def test_image(self):
        self.assertEqual(twin_caps(12).count(earlier=6), 1)
        self.assertEqual(twin_caps(13).count(earlier=12), inf)
        self.assertEqual(twin_caps(14).count(earlier=12), 1)
        roofs = Meter("s", "f", (), [("s", "low", 1, ()), ("f", "low", 1, ()),
                                      ("s", "high", 2, ()), ("f", "high", 2, ())], 8)
        self.assertEqual([roofs.count(c) for c in (0, 2, 4, 8)], [0, 1, 2, 3])


if __name__ == "__main__":
    unittest.main()
