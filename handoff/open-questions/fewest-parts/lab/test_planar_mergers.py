"""Checks for research/spaces/planar_mergers.md. Plain python3, no packages."""

from math import gcd, inf
from random import Random
import unittest

from planar_mergers import (Crossing, Planar, merging_boxes,
                            preimage_parts, winding_tube)
from test_single_meter import Meter


def reduce(word):
    out = []
    for x in word:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


def images(far, n):
    """Free words in the holes 1, 2 of a section for the n-1 holes of an edge."""
    out = [()] * n
    holes = list(range(1, len(far)))
    if len(holes) == 2 and far[1] == far[2]:
        out[far[1]] = (1, 2)
    elif len(holes) == 2 and far[1] > far[2] > 0:
        out[far[1]], out[far[2]] = (1,), (1, 2, -1)
    else:
        for d in holes:
            out[far[d]] = (d,)
    return out[1:]


class Words:
    """Direct search over all labelled walks with a bound on total label length."""

    def __init__(self, planar, bound):
        self.p, self.bound, self.parent = planar, bound, {}
        self.maps = {i: list(zip(images(e[4], e[3]), images(e[5], e[3])))
                     for i, e in planar.edges.items()}
        for word, _ in planar.walks():
            sizes = [planar.circles[planar.start]] + [planar.circles[planar.edges[i][1]] for i in word]
            for labels in self.fill([s - 1 for s in sizes], bound):
                self.parent[word, labels] = word, labels
        for state in list(self.parent):
            for nxt in self.moves(*state):
                if nxt in self.parent:
                    self.parent[self.find(nxt)] = self.find(state)

    def fill(self, ranks, bound):
        if not ranks:
            yield ()
            return
        layer = [()]
        for length in range(bound + 1):
            for w in layer:
                for rest in self.fill(ranks[1:], bound - length):
                    yield (w,) + rest
            layer = [w + (x,) for w in layer for d in range(1, ranks[0] + 1)
                     for x in (d, -d) if not w or w[-1] != -x]

    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def moves(self, word, labels):
        for j, i in enumerate(word):
            for a, b in self.maps[i]:
                back = tuple(-x for x in reversed(b))
                new = list(labels)
                new[j], new[j+1] = reduce(labels[j] + a), reduce(back + labels[j+1])
                yield word, tuple(new)
            if j + 1 < len(word) and word[j+1] == -i and not labels[j+1]:
                yield (word[:j] + word[j+2:],
                       labels[:j] + (reduce(labels[j] + labels[j+2]),) + labels[j+3:])

    def classes(self, length):
        """Classes met by short labels, for each reduced walk."""
        out = {}
        for word, labels in self.parent:
            if sum(map(len, labels)) <= length:
                out.setdefault(reduce(word), set()).add(self.find((word, labels)))
        return {k: len(v) for k, v in out.items()}


def random_diagram(rng, most, cap, vertices=3, edges=3):
    circles = {v: rng.randint(1, most) for v in range(vertices)}
    links = []
    for _ in range(rng.randint(1, edges)):
        u, v = rng.sample(range(vertices), 2)
        n = rng.randint(1, 4)
        ends = [[0] + [rng.randrange(n) for _ in range(circles[w]-1)] for w in (u, v)]
        links.append((u, v, rng.randint(1, 2), n, *ends))
    return Planar(rng.randrange(vertices), rng.randrange(vertices), circles, links, cap)


def alexander(p, q):
    """Coefficients for the two-bridge knot with odd p, q, by Fox derivatives.

    Group: a, b with a w = w b and w = b^s1 a^s2 b^s3 ..., s_i = (-1)^floor(iq/p).
    """
    w = [("ab"[i % 2], (-1) ** (i * q // p)) for i in range(1, p)]
    relation = [("a", 1)] + w + [("b", -1)] + [(x, -s) for x, s in reversed(w)]
    out, power = {}, 0
    for x, s in relation:
        power -= s < 0
        if x == "a":
            out[power] = out.get(power, 0) + s
        power += s > 0
    assert power == 0
    live = [k for k in out if out[k]]
    return [out.get(k, 0) for k in range(min(live), max(live) + 1)]


class PlanarMergers(unittest.TestCase):
    def test_capped_rings(self):
        # The housing of single_meter.md, now as surfaces.
        edges = [("floor", "a", 3, 1, [0], [0, 0]), ("floor", "b", 3, 1, [0], [0, 0]),
                 ("a", "A", 1, 2, [0, 1], [0]), ("b", "B", 1, 2, [0, 1], [0])]
        circles = {"floor": 1, "a": 2, "b": 2, "A": 1, "B": 1}
        self.assertEqual([Planar("floor", "floor", circles, edges, c).count()
                          for c in (0, 5, 6, 7, 8, 11, 12, 13, 14)],
                         [1, 1, inf, inf, 1, 1, inf, inf, 1])

    def test_against_one_hole_algorithm(self):
        rng = Random(3)
        seen = set()
        for _ in range(700):
            p = random_diagram(rng, 2, rng.randint(0, 5))
            links = []
            for i in sorted(i for i in p.edges if i > 0):
                u, v, gap, n, low, high = p.edges[i]
                pairs = [(int(low[1:] == (b,)), int(high[1:] == (b,))) for b in range(1, n)]
                links.append((u, v, gap, pairs))
            old = Meter(p.start, p.finish, {v for v in p.circles if p.circles[v] == 2},
                        links, p.cap).count()
            self.assertEqual(old, p.count())
            seen.add(old)
        self.assertTrue({0, 1, 2, inf} <= seen)

    def test_two_holes_against_word_search(self):
        rng = Random(8)
        tally = {1: 0, inf: 0}
        for _ in range(500):
            p = random_diagram(rng, 3, rng.randint(1, 4))
            walks = list(p.walks())
            slots = max((len(w) + 1 for w, _ in walks), default=1)
            if len(walks) > 12 or slots > 5:
                continue
            words = Words(p, [5, 5, 5, 4, 3][slots - 1])
            few, many = words.classes(1), words.classes(2)
            for walk, number in p.table().items():
                tally[number] += 1
                if number == 1:
                    self.assertEqual(few[walk], 1)
                else:
                    self.assertGreater(many[walk], few[walk])
        self.assertGreater(min(tally.values()), 50)

    def test_four_dimensional_tube(self):
        for k in range(1, 7):
            ball, ring, path = merging_boxes(k)
            n = len(path)
            self.assertEqual(len(set(path)), n)
            self.assertTrue(set(path) <= ring < ball)
            # Closed cubes: neighbours share a face. Around a corner the two outer
            # cubes also share an edge with the middle one. Corners are not
            # consecutive and all other pairs are disjoint. So the nerve is a
            # circle with some separate filled triangles attached along two sides.
            corner = []
            for i in range(n):
                for j in range(i):
                    gap = sorted(abs(a-b) for a, b in zip(path[i], path[j]))
                    apart = min(i - j, n - i + j)
                    if apart == 1:
                        self.assertEqual(gap, [0, 0, 1])
                    elif apart == 2 and gap == [0, 1, 1]:
                        corner.append((j + 1) % n if i - j == 2 else (i + 1) % n)
                    else:
                        self.assertGreater(gap[2], 1)
            self.assertTrue(all((c + 1) % n not in corner for c in corner))
            # k lifts in every cyclic cover whose order is a multiple of k.
            for m in range(1, 4):
                self.assertEqual(preimage_parts(k, k*m), k)

    def test_two_bridge_knots(self):
        self.assertEqual([abs(x) for x in alexander(3, 1)], [1, 1, 1])
        self.assertEqual([abs(x) for x in alexander(5, 3)], [1, 3, 1])
        for p in range(3, 26, 2):
            for q in range(1, p, 2):
                if gcd(p, q) == 1:
                    d = alexander(p, q)
                    self.assertEqual(d, d[::-1])
                    self.assertEqual(abs(sum(d)), 1)
                    self.assertEqual(abs(sum(x * (-1)**i for i, x in enumerate(d))), p)
                    self.assertGreater(len(d), 2)

    def test_crossing_is_reported(self):
        # Three holes, one pair capped above: outside the theorem.
        p = Planar("s", "s", {"s": 4, "t": 2},
                   [("s", "t", 1, 3, [0, 1, 1, 2], [0, 2])], 2)
        with self.assertRaises(Crossing):
            p.count()
        p = Planar("s", "s", {"s": 4, "t": 2},
                   [("s", "t", 1, 3, [0, 1, 1, 2], [0, 2])], 1)
        self.assertEqual(p.count(), inf)


if __name__ == "__main__":
    unittest.main()
