"""Full reversible graph checks and local cochain experiments."""
from collections import Counter
from itertools import combinations
import unittest

if __package__:
    from .dock_rank import board, links, orders, shortest, signature
else:
    from dock_rank import board, links, orders, shortest, signature


class DockTests(unittest.TestCase):
    def test_full_graph(self):
        for link, total, expected in [
            ('2', 1728, [(855, 2505), (295, 843)]),
            ('3', 129024, [(3276, 12720), (1102, 4248)]),
            ('pinched', 86400, [(2754, 10542), (928, 3522)])
        ]:
            s, pair = links(link)
            for shared in (False, True):
                g = board(3, s, pair, shared)
                self.assertEqual((len(g), sum(map(len, g.values())) // 2), expected[shared])
                for i in range(3):
                    result = shortest(g, ('s', i))
                    self.assertEqual(set(result), set(g))
                    for j in range(3):
                        self.assertEqual(result['t', j], (s + 7, total))
            self.assertEqual([orders(s, f) for f in pair], [total] * 2)

    def test_all_small_reports(self):
        for name in ('2', '3', 'pinched'):
            s, pair = links(name)
            def report(faces, mask):
                # At pulse release only numbered labels in the face moved.
                # The two orders on either side are independent permutations.
                return Counter((f.bit_count(), f & mask) for f in faces if f)
            k = 3 if name == '3' else 2
            for labels in combinations(range(s), k):
                mask = sum(1 << i for i in labels)
                self.assertEqual(report(pair[0], mask), report(pair[1], mask))
            probe = 0b1010010 if name == 'pinched' else sum(1 << (2*i) for i in range(k+1))
            self.assertIn(probe, pair[0])
            self.assertNotIn(probe, pair[1])

    def test_ring_obstruction(self):
        for name, expected in [
            ('2', [((1, 2, 0), 0), ((1, 3, 1), 1)]),
            ('3', [((1, 0, 21, 0), 21), ((1, 0, 22, 1), 22)]),
            ('pinched', [((1, 2, 1), 0), ((1, 2, 1), 1)])
        ]:
            self.assertEqual([signature(f) for f in links(name)[1]], expected)
        # All products of degree-one classes on a tetrahedral sphere vanish.
        self.assertEqual(signature(set(range(15))), ((1, 0, 1), 1))
        self.assertEqual(signature(set(range(16))), ((1, 0, 0, 0), 0))


if __name__ == '__main__':
    unittest.main()
