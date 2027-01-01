"""Find the fewest linear extensions that preserve each original interval.

python -B lab/test_bare_diagrams.py --full also checks all naturally
labeled orders on six elements. No isomorphism quotient or output files.
"""
from collections import Counter
from itertools import combinations, product
import sys
import unittest

if __package__:
    from .merge_prices import linear_orders
else:
    from merge_prices import linear_orders

FULL = '--full' in sys.argv


def natural_orders(n):
    """Add the greatest label over each possible downset."""
    if not n:
        yield []
        return
    for p in natural_orders(n-1):
        for bits in product((0, 1), repeat=n-1):
            down = {i for i, b in enumerate(bits) if b}
            if all(p[i] <= down for i in down):
                yield p+[down]


def covering_orders(p):
    """Return explicit orders attaining the pointed bound."""
    n = len(p)
    outside = [(a, x, b) for b in range(n) for a in p[b] for x in range(n)
               if x not in (a, b) and not (a in p[x] and x in p[b])]
    full = (1 << len(outside))-1
    masks = {}
    for order in linear_orders(p):
        indices = [order.index(i) for i in range(n)]
        mask = sum(1 << k for k, (a, x, b) in enumerate(outside)
                   if indices[x] < indices[a] or indices[x] > indices[b])
        if mask == full:
            return (order,)
        masks.setdefault(mask, order)
    for count in range(2, n+1):
        for group in combinations(masks, count):
            found = 0
            for m in group:
                found |= m
            if found == full:
                return tuple(masks[m] for m in group)
    raise AssertionError('Missing realizer')


def valid(p, orders):
    """Directly form the extension Q, without testing triples as above."""
    n = len(p)
    q = [{x for x in range(n) if all(row.index(x) < row.index(y) for row in orders)}
         for y in range(n)]
    def interval(rel, a, b):
        return {x for x in rel[b] if a in rel[x]}
    return all(p[b] <= q[b] and all(interval(p, a, b) == interval(q, a, b)
                                     for a in p[b]) for b in range(n))


def census(n):
    counts = Counter()
    for p in natural_orders(n):
        orders = covering_orders(p)
        if not valid(p, orders):
            raise AssertionError((p, orders))
        counts[len(orders)] += 1
    return counts


class BareDiagrams(unittest.TestCase):
    def test_pointed_counts(self):
        self.assertEqual(census(5), {1: 52, 2: 305})
        if FULL:
            self.assertEqual(census(6), {1: 203, 2: 4599, 3: 22})

    def test_standard_and_new_bottom(self):
        p = [set(), set(), set(), {1, 2}, {0, 2}, {0, 1}]
        self.assertEqual(len(covering_orders(p)), 2)
        with_bottom = [set()] + [{0} | {x+1 for x in pred} for pred in p]
        self.assertEqual(len(covering_orders(with_bottom)), 3)


if __name__ == '__main__':
    unittest.main(argv=[sys.argv[0]])
