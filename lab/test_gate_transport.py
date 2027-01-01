"""Verify the two gluing patterns without enumerating factorially many orders."""
import unittest
from itertools import combinations
from math import factorial

if __package__:
    from .gate_transport import generate, invariants, marginals, orders
else:
    from gate_transport import generate, invariants, marginals, orders


class GateTransportTests(unittest.TestCase):
    def test_gate_families(self):
        for k, expected, counts in ((2, (1, 6, 6, 1), (476, 456)),
                                    (3, (1, 1, 43, 44, 1), (2152, 2108)),
                                    (4, (1, 1, 0, 205, 206, 1), (10156, 10064))):
            for compact in (False, True):
                n, (a, b) = generate(k, compact)
                with self.subTest(k=k, compact=compact):
                    self.assertEqual(n, 8*(k+1)+1 if compact else 10*(k+1))
                    for parity, f in enumerate((a, b)):
                        self.assertEqual(len(f)-1, counts[compact])
                        self.assertTrue(all(1 << i in f for i in range(n)))
                        self.assertTrue(all((m ^ (1 << i)) in f for m in f
                                            for i in range(m.bit_length()) if m >> i & 1))
                        self.assertEqual(invariants(f), (expected, 1-parity))
                    self.assertEqual(orders(n, a), orders(n, b))
                    self.assertEqual(marginals(a, k), marginals(b, k))
                    # All first choices along a single level of the product.
                    probe = sum(1 << (6*i) for i in range(k+1))
                    self.assertIn(probe, a)
                    self.assertNotIn(probe, b)

    def test_direct_two_labels(self):
        n, pair = generate(2, True)
        # Each ordered set of two watched labels gives four possible sides
        # of the pulse. Count complete records for each without inversion.
        def reports(faces, watched):
            from collections import Counter
            h = Counter()
            for f in faces:
                if f:
                    a = f.bit_count()
                    h[a, f & watched] += factorial(a)*factorial(n-a)
            return h
        for x, y in combinations(range(n), 2):
            mask = (1 << x) + (1 << y)
            self.assertEqual(reports(pair[0], mask), reports(pair[1], mask))


if __name__ == '__main__':
    unittest.main()
