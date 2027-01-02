"""Finite checks for typed matching covers in research/words/peg_cover.md."""
from itertools import groupby, product
from math import comb
import unittest


def certificate(types, bits):
    """Return one noncrossing witness and compression data, or None."""
    pairs = []
    packets = []
    records = []
    decisions = []

    def join(left, right, history):
        same = bits[left[-1]] == bits[right[0]]
        history.append(same)
        if same:
            return left + right
        k = min(len(left), len(right))
        pairs.extend(zip(reversed(left[-k:]), right[:k]))
        return left[:-k] + right[k:]

    def compress(units, history):
        if len(units) <= 1:
            return units[0] if units else ()
        if len(units) % 2:
            head = compress(units[:-1], history)
            return join(head, units[-1], history) if head else units[-1]
        larger = [join(a, b, history) for a, b in zip(units[::2], units[1::2])]
        return compress([p for p in larger if p], history)

    for _, run in groupby(range(len(types)), types.__getitem__):
        local = []
        packet = compress([(i,) for i in run], local)
        records.append(tuple(local))
        if packet:
            packets.append(packet)

    surviving = [types[p[0]] for p in packets]
    while packets:
        for i, (p, q) in enumerate(zip(packets, packets[1:])):
            if types[p[0]] == types[q[0]]:
                joined = join(p, q, decisions)
                packets[i:i+2] = [joined] if joined else []
                break
        else:
            return None
    return tuple(sorted(pairs)), (tuple(records), tuple(decisions)), surviving


def releases(exponents, bits):
    """Independent ordinary free reduction with both peg names expanded."""
    stack = []
    for exponent, bit in zip(exponents, bits):
        for peg in ((2, 1) if bit else (1, 2)):
            letter = peg if exponent > 0 else -peg
            for _ in range(abs(exponent)):
                if stack and stack[-1] == -letter:
                    stack.pop()
                else:
                    stack.append(letter)
    return not stack


class CoverTests(unittest.TestCase):
    def test_bounds(self):
        h, z = [1, 1], [1, 0]
        for p in range(1, 129):
            for values in (h, z):
                values.append(sum(comb(p, j) * values[j] for j in range(p + 1)))
            h.append(2 * h[-1] - z[-1])
            z.append(0)
        self.assertEqual(h[1:8], [1, 2, 3, 5, 8, 13, 22])
        for length, count in enumerate(h[1:], 1):
            self.assertLessEqual(count**4, 1 << (3 * length - 2))
            self.assertLessEqual(2 * z[length], count)
            if length not in (2, 4):
                self.assertLessEqual((4 * count)**9, 88**(length + 2))
        self.assertEqual((4 * h[7])**9, 88**9)
        # Rational enclosures for the two square-root inequalities
        # at the exceptional lengths, and for the induction threshold.
        from fractions import Fraction
        lo, hi = Fraction(1644, 1000), Fraction(1645, 1000)
        self.assertTrue(lo**9 < 88 < hi**9)
        a, b = Fraction(1414, 1000), Fraction(1415, 1000)
        self.assertTrue(a*a < 2 < b*b)
        # For L=2 the first inequality is an identity.
        self.assertLess(2 * (hi**2 - a) + 3 * b, lo**4)
        for length in (2, 4):
            self.assertLess((1+b) * (hi**2-a) * z[length] + 4 * (h[length]-z[length]),
                            lo**(length+2))
        upper = (hi**2/4 * (1+hi)**10 + 1 - lo**2/4
                 + 10 * (2 - lo**4/4) + 45 * (5 - lo**6/4))
        self.assertLess(2 * upper, Fraction(22700))
        self.assertLess(Fraction(23100), lo**23/4)

    def test_nested(self):
        pairs, (_, decisions), live = certificate((1, 1, 2, 3, 3, 2, 1, 1),
                                                  (0, 0, 1, 1, 0, 0, 1, 1))
        self.assertEqual(pairs, ((0, 7), (1, 6), (2, 5), (3, 4)))
        self.assertEqual(live, [1, 2, 2, 1])
        self.assertEqual(decisions, (False, False))

    def test_packets(self):
        for size in (2, 4, 6, 8):
            values = (-2, -1, 1, 2) if size <= 6 else (-1, 1)
            for exponents in product(values, repeat=size):
                if sum(exponents):
                    continue
                types = tuple(t if i % 2 == 0 else -t for i, t in enumerate(exponents))
                covered = {}
                for bits in product((0, 1), repeat=size):
                    answer = certificate(types, bits)
                    self.assertEqual(answer is not None, releases(exponents, bits))
                    if answer is None:
                        continue
                    pairs, record, live = answer
                    same = sum(a == b for a, b in zip(live, live[1:]))
                    self.assertLessEqual(2 * len(record[1]), len(live) + same)
                    self.assertEqual(covered.setdefault(record, pairs), pairs)
                    self.assertLess(2 * len(record[1]), len(record[0]))
                    self.assertEqual(sorted(p for edge in pairs for p in edge), list(range(size)))
                    for a, b in pairs:
                        self.assertNotEqual(bits[a], bits[b])
                        self.assertEqual(exponents[a], -exponents[b])
                        self.assertFalse(any(a < c < b < d for c, d in pairs))
                self.assertLessEqual(len(covered)**4, 1 << (3 * size - 2))
                self.assertLessEqual(len(covered)**9, 88**size)


if __name__ == "__main__":
    unittest.main()
