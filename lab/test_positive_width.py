"""Rebuild the pin and positive-width layouts and compare their complete probes."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import unittest

if __package__:
    from .box_readings import count, learn, travel
else:
    from box_readings import count, learn, travel


def pattern_chains(n, pins):
    k = n+2
    p = "H"*k
    a = ["L"*(i+1)+"H"*(k-i-1) for i in range(n+1)]
    b = ["F"+"H"*(k-1)]+["F"+"L"*(i-1)+"F"+"H"*(k-i-1) for i in range(1, n+1)]
    if pins:
        return [[p]+b, a]
    return [[p]+b[:i+1]+[a[i]] for i in range(n+1)]


def layout(n, pins):
    chains = pattern_chains(n, pins)
    copies = Counter(b for chain in chains for b in chain)
    boxes = [[] for _ in range(n+2)]
    for chain in chains:
        for i, box in enumerate(boxes):
            lo = sum(Q(6, copies[b]) for b in chain if b[i] == "H")
            hi = lo+sum(Q(6, copies[b]) for b in chain if b[i] == "F")
            box.append((lo, hi+(chain[-1][i] == "H")))
    return boxes


def bill(w, boxes):
    return travel(w, boxes, weights=[Q(1, 12)]*len(boxes[0]))


class PositiveWidths(unittest.TestCase):
    def test_tables(self):
        pins = [[(6, 24), (0, 0)], [(12, 18), (6, 6)],
                [(18, 24), (12, 12)], [(24, 25), (18, 19)]]
        free = [[(2, 4), (2, 7), (2, 13)], [(10, 11), (4, 7), (4, 7)],
                [(10, 11), (13, 14), (7, 13)], [(10, 11), (13, 14), (19, 20)]]
        for mode, boxes in [(True, pins), (False, free)]:
            self.assertEqual(layout(2, mode), boxes)
            self.assertEqual(bill((0, 2, 3, 1, 0), boxes), 14)

    def test_full_probe_set(self):
        for n in range(1, 6):
            pins, free = layout(n, True), layout(n, False)
            self.assertEqual((len(pins[0]), len(free[0])), (2, n+1))
            self.assertTrue(all(l < r for box in free for l, r in box))
            for boxes in (pins, free):
                self.assertTrue(all(any(l > 0 for l, r in box) for box in boxes))
                for x, y in combinations(boxes, 2):
                    self.assertTrue(any(b < c or d < a for (a, b), (c, d) in zip(x, y)))
            queries = set()

            def compare(w):
                queries.add(w)
                a = bill(w, pins)
                self.assertEqual(a, bill(w, free), w)
                return a

            learn(n+2, 1, compare)
            self.assertEqual(len(queries), count(n+2))


if __name__ == "__main__":
    unittest.main()
