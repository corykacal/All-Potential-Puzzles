"""Check the chain packing against reduced words and threshold-level counts."""
from collections import Counter
from itertools import product
from math import comb
import unittest

if __package__:
    from .window_parity import chains, price, twins
else:
    from window_parity import chains, price, twins


def profiles(boxes, s):
    """Lengths with a given free mask, only where the anchor is high."""
    counts = Counter()
    for j, (h, _) in enumerate(boxes[0][1:], 1):
        for level in range(1, h+1):
            counts[sum(1 << i for i in range(s) if boxes[i+1][j][1] >= level)] += 1
    return counts


class ParityTests(unittest.TestCase):
    def test_partition(self):
        for n in range(11):
            partition = list(chains(n))
            self.assertEqual(len(partition), comb(n, n//2))
            self.assertEqual(sorted(m for c in partition for m in c), list(range(1 << n)))
            for c in partition:
                self.assertEqual(c[0].bit_count()+c[-1].bit_count(), n)
                self.assertTrue(all((a & b) == a and (b-a).bit_count() == 1
                                    for a, b in zip(c, c[1:])))

    def test_all_profiles(self):
        for labels in range(3, 13):
            a, b, word = twins(labels)
            s = 2*((labels-1)//2)
            count = comb(s, s//2)
            for boxes in (a, b):
                self.assertTrue(all(len(box) == count+1 for box in boxes))
                self.assertTrue(all(lo < hi for box in boxes for lo, hi in box))
            left, right = profiles(a, s), profiles(b, s)
            for m in range(1 << s):
                self.assertEqual(left[m]-right[m], (-1)**m.bit_count())
            expected = 5*s+5+2*count+(1 << (s+1))
            self.assertEqual((price(word, a), price(word, b)), (expected, expected+2))
            self.assertEqual(len(word), s+3)

    def test_every_shorter_word(self):
        for labels in range(3, 7):
            a, b, witness = twins(labels)
            for n in range(1, len(witness), 2):
                for word in product(range(labels), repeat=n):
                    if all(x != y for x, y in zip(word, word[1:])):
                        self.assertEqual(price(word, a), price(word, b))


if __name__ == '__main__':
    unittest.main()
