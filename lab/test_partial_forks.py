"""Two budget axes for proper subdivisions of S3. No external dependencies."""

from collections import Counter
from itertools import combinations, product
import unittest


ARMS = tuple((i, j) for i in range(3) for j in range(3) if i != j)
ORDERS = ("x0 y02 x1 y12 b2 y10 x2 y21 b1 y20 b0",
          "x2 y20 x1 y10 b0 y12 y21 x0 b1 y02 b2")


def order(lengths):
    """Build the strict order independently from the two proposed lists."""
    relations = set()
    for i, j in ARMS:
        path = [f"x{i}"] + [f"y{i}{j}.{k}" for k in range(lengths[i, j])] + [f"b{j}"]
        relations.update(combinations(path, 2))
    return relations


def lists(lengths):
    i, j = next(a for a in ARMS if not lengths[a])
    rename = (i, j, 3-i-j)

    def expand(word):
        for token in word.split():
            a = rename[int(token[1])]
            if token[0] == "y":
                b = rename[int(token[2])]
                for k in range(lengths[a, b]):
                    yield f"y{a}{b}.{k}"
            else:
                yield f"{token[0]}{a}"

    return tuple(tuple(expand(word)) for word in ORDERS)


def intersection(first, second):
    return set(combinations(first, 2)).intersection(combinations(second, 2))


def constant_sources(active, p, q):
    """One old lower bound of all targets per component of new arrows."""
    unseen = q - p
    source = {}
    while unseen:
        group = [unseen.pop()]
        for a, b in group:
            touching = {(c, d) for c, d in unseen
                        if (b == d and ((a, c) in q or (c, a) in q))
                        or (a == c and ((b, d) in p or (d, b) in p))}
            unseen.difference_update(touching)
            group.extend(touching)
        choices = [s for s in active if all(s == b or (s, b) in p for _, b in group)]
        if not choices:
            return None
        source.update(dict.fromkeys(group, min(choices)))
    return source


class PartialForkTests(unittest.TestCase):
    def check_assignment(self, active, p, q):
        self.assertLessEqual(p, q)
        source = constant_sources(active, p, q)
        self.assertIsNotNone(source)
        # A constant tagged s denotes the image of the chosen vertex at s.
        # Old postcomposition keeps its tag. A final constant overrides it.
        for a, b in q:
            for c in active:
                if (b, c) not in q:
                    continue
                if (a, c) in p:
                    self.assertIn((a, b), p)
                    self.assertIn((b, c), p)
                else:
                    composite = source.get((b, c), source.get((a, b)))
                    self.assertEqual(composite, source[a, c])

    def check_lengths(self, lengths, supports):
        p = order(lengths)
        first, second = lists(lengths)
        stages = {v for pair in p for v in pair}
        self.assertEqual(len(first), len(stages))
        self.assertEqual(len(second), len(stages))
        self.assertEqual(set(first), stages)
        self.assertEqual(set(second), stages)
        q = intersection(first, second)
        i, j = next(a for a in ARMS if not lengths[a])
        k = 3-i-j
        left = {x for x in stages if x == f"x{j}" or x.startswith(f"y{j}")}
        right = {x for x in stages if x == f"b{j}" or x.startswith(f"y{k}{j}.")}
        self.assertEqual(q - p, set(product(left, right)))
        if not supports:
            self.check_assignment(stages, p, q)
            return Counter()
        counts = Counter()
        for mask in range(1 << len(first)):
            active = {x for z, x in enumerate(first) if mask >> z & 1}
            if any(a in active and b not in active for a, b in p):
                continue
            empty = tuple(x for x in first if x not in active)
            pair = [empty + tuple(x for x in seq if x in active) for seq in (first, second)]
            actual = intersection(*pair)
            self.assertLessEqual(p, actual)
            self.assertTrue(all(b in active for a, b in actual if a in active))
            self.check_assignment(active, {(a, b) for a, b in p if a in active},
                                  {(a, b) for a, b in actual if a in active})
            counts[sum(lengths.values()), bool(active)] += 1
        return counts

    def test_proper_subdivisions(self):
        count = Counter()
        for pattern in product(range(2), repeat=6):
            if all(pattern):
                continue
            lengths = dict(zip(ARMS, pattern))
            count.update(self.check_lengths(lengths, supports=True))
        self.assertEqual([count[k, False] for k in range(6)], [1, 6, 15, 20, 15, 6])
        self.assertEqual([count[k, True] for k in range(6)], [17, 150, 555, 1104, 1248, 762])

    def test_longer_chains(self):
        for missing in ARMS:
            lengths = {a: 0 if a == missing else 1 + i % 4 for i, a in enumerate(ARMS)}
            self.check_lengths(lengths, supports=False)

    def test_disjoint_fork_rejected(self):
        p = {("a", "s"), ("b", "s")}
        q = p | {("x", "a"), ("x", "b"), ("x", "s")}
        self.assertIsNone(constant_sources(set("absx"), p, q))


if __name__ == "__main__":
    unittest.main()
