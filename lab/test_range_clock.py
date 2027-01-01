"""Check both clock conventions on every ordering of S3, in traversal order."""
from itertools import permutations
import unittest

if __package__:
    from .power_tape import _reflections
else:
    from power_tape import _reflections


def mul(first, second):
    return tuple(second[i] for i in first)


def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def fold(i):
    return i // 2 if i % 2 == 0 else -1 - i // 2


def lengths(table):
    """Shortest weighted Cayley lengths by relaxation on the six vertices."""
    n = len(table)
    edges = [(h, 1 + min(i, n-i)) for i, g in enumerate(table)
             for h in (g, inverse(g))]
    dist = {tuple(range(3)): 0}
    while True:
        old = dist.copy()
        for x, price in old.items():
            for g, delta in edges:
                y = mul(x, g)
                dist[y] = min(dist.get(y, price + delta), price + delta)
        if dist == old:
            return dist


class RangeClock(unittest.TestCase):
    def test_all_orders(self):
        checked = 0
        for order in permutations(permutations(range(3))):
            folded = tuple(order[fold(i) % 6] for i in range(12))
            for table in (order, folded):
                n = len(table)
                for period in range(1, n):
                    self.assertNotEqual(table, table[period:] + table[:period])
                price = lengths(table)
                labels = sorted(price, key=price.get)
                for i, g in enumerate(table):
                    perm = tuple(labels.index(mul(x, g)) for x in labels)
                    a, b = _reflections(perm)
                    for pos in range(12):
                        self.assertEqual(b[a[b[a[pos]]]], 2*perm[pos//2] + pos%2)
                        for out in (a[pos], b[pos]):
                            self.assertLessEqual(price[labels[out//2]],
                                                 3*price[labels[pos//2]] + 1 + min(i, n-i))
                            checked += 1
        self.assertEqual(checked, 311040)


if __name__ == '__main__':
    unittest.main()
