"""Balanced passes for the three-survivor hanging in research/words/peg_orders.md."""

from itertools import combinations, islice, product
from math import comb
import sys
import unittest


def masks(n):
    """Return the negative-pass masks. Peg labels in a mask are zero-based."""
    if not isinstance(n, int) or n < 3:
        raise ValueError("need at least three pegs")
    d = (n - 1).bit_length()
    size = 2
    while comb(size, size // 2) < d:
        size += 1
    flips = [0] * size
    for bit, tag in enumerate(islice(combinations(range(size), size // 2), d)):
        for i in tag:
            flips[i] |= 1 << bit
    return flips


def winding(n):
    """Yield signed one-based peg labels one turn at a time."""
    flips = masks(n)
    for i, mask in enumerate(flips):
        if i < len(flips) // 2:
            yield from range(n, 0, -1)
        else:
            yield from range(1, n + 1)
        for key in reversed(range(1 << (n - 1).bit_length())):
            peg = key ^ mask
            if peg < n:
                yield -peg - 1


def reduce_on(word, labels):
    stack = []
    for v in word:
        if abs(v) in labels:
            if stack and stack[-1] == -v:
                stack.pop()
            else:
                stack.append(v)
    return stack


def signed_abc(word, labels):
    """Count signed ordered subsequences by independent prefix sums."""
    a, b, c = labels
    one = two = three = 0
    for v in word:
        sign = 1 if v > 0 else -1
        if abs(v) == a:
            one += sign
        if abs(v) == b:
            two += sign * one
        if abs(v) == c:
            three += sign * two
    return three


class PegOrdersTests(unittest.TestCase):
    def test_rounds(self):
        # Arbitrary incoming ab counter, zero total on each single peg.
        for p, x, y, close_left in product(range(2), repeat=4):
            pos = (3, 2, 1) if p else (1, 2, 3)
            if close_left:
                pair = (2, 1) if x else (1, 2)
                neg = (3,) + pair if y else pair + (3,)
            else:
                pair = (3, 2) if x else (2, 3)
                neg = pair + (1,) if y else (1,) + pair
            block = pos + tuple(-j for j in reversed(neg))
            for start in [(), (1, 2, -1, -2), (2, 1, -2, -1)]:
                self.assertEqual(signed_abc(start + block, (1, 2, 3)), int(neg[-1] == 2))

    def test_nonpowers_and_powers(self):
        for n in [*range(3, 19), 23, 32, 33]:
            turns = list(winding(n))
            flips = masks(n)
            self.assertEqual(len(turns), 2 * n * len(flips))
            for pair in combinations(range(1, n + 1), 2):
                self.assertEqual(reduce_on(turns, pair), [])
            for triple in combinations(range(1, n + 1), 3):
                a, b, c = (v - 1 for v in triple)
                i, j = sorted(((a ^ b).bit_length() - 1, (b ^ c).bit_length() - 1))
                expected = sum(bool(m & (1 << j)) and not m & (1 << i) for m in flips)
                self.assertGreater(expected, 0)
                reduced = reduce_on(turns, triple)
                self.assertTrue(reduced)
                self.assertEqual(signed_abc(reduced, triple), expected)
                self.assertEqual(signed_abc(turns, triple), expected)

    def test_thresholds(self):
        for size in range(2, 11):
            width = comb(size, size // 2)
            self.assertEqual(len(masks(1 << width)), size)
            self.assertEqual(len(masks((1 << width) + 1)), size + 1)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--show":
        n = int(sys.argv[2])
        for i, turn in enumerate(winding(n), 1):
            print(turn, end="\n" if i % n == 0 else " ")
    else:
        unittest.main()
