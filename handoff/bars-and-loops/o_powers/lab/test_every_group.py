import random
import sys
import unittest
from itertools import permutations
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import every_group as e


def table_of(elements, times):
    place = {g: i for i, g in enumerate(elements)}
    return [[place[times(a, b)] for b in elements] for a in elements]


def symmetric(n):
    items = sorted(permutations(range(n)))
    return table_of(items, lambda a, b: tuple(a[i] for i in b))


def quaternion():
    signs = {(1, 2): 0, (2, 3): 0, (3, 1): 0, (2, 1): 1, (3, 2): 1, (1, 3): 1, (1, 1): 1, (2, 2): 1, (3, 3): 1}
    items = [(s, u) for s in (0, 1) for u in range(4)]
    return table_of(items, lambda a, b: ((a[0]+b[0]+signs.get((a[1], b[1]), 0)) % 2, a[1] ^ b[1]))


def reduce(word):
    out = []
    for x in word:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return out


class EveryGroup(unittest.TestCase):
    def test_groups(self):
        groups = [symmetric(2), [[(a+b) % 3 for b in range(3)] for a in range(3)],
                  [[a ^ b for b in range(4)] for a in range(4)], symmetric(3)]
        for table in groups:
            t, m = e.lengths(len(table))
            self.assertEqual(e.check(table, t, m), (True, True, True))

    def test_quaternion_with_short_lengths(self):
        # a set of eight numbers with different sums modulo 73, times four
        t = [4*a for a in (0, 1, 3, 7, 15, 31, 36, 54)]
        self.assertEqual(e.check(quaternion(), t, 4*73), (True, True, True))

    def test_bad_lengths_are_seen(self):
        table = symmetric(2)
        self.assertFalse(e.check(table, [0, 2], 12)[0])         # 2 + 0 = 2
        self.assertFalse(e.check(table, [0, 3], 12)[0])         # 3 + 0 + 0 = 3
        four = [[a ^ b for b in range(4)] for a in range(4)]
        self.assertFalse(e.check(four, [0, 4, 8, 12], 48)[2])   # 4 + 8 = 0 + 12

    def test_word_identity(self):
        """X^(t-1) Y^t Z^(t-1) Y^(-1) equals X^(-1) D(t) X in the free group, with Z = (XY)^(-1)."""
        x, y = 1, 2
        for t in range(1, 12):
            z = [-y, -x]
            left = [x]*(t-1) + [y]*t + z*(t-1) + [-y]
            right = [-x] + [x]*t + [y]*t + z*t + [x]
            self.assertEqual(reduce(left), reduce(right))

    def test_word_identity_in_permutations(self):
        rng = random.Random(1)
        for _ in range(20):
            n = rng.randrange(3, 9)
            x, y = (rng.sample(range(n), n) for _ in range(2))
            mul = lambda a, b: [a[i] for i in b]
            inv = lambda a: [a.index(i) for i in range(n)]
            def power(a, k):
                out = list(range(n))
                for _ in range(k):
                    out = mul(out, a)
                return out
            z = inv(mul(x, y))
            for t in range(1, 9):
                left = mul(mul(mul(power(x, t-1), power(y, t)), power(z, t-1)), inv(y))
                read = mul(mul(power(x, t), power(y, t)), power(z, t))
                self.assertEqual(left, mul(mul(inv(x), read), x))


if __name__ == "__main__":
    unittest.main()
