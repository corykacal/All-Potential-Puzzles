"""Check rank obstructions and reconstruct each width witness on actual masks."""
from math import comb
import unittest

if __package__:
    from .detents import ticks
    from .detent_width import block_partition, blocks
    from .detent_width import CASES, jump_bound, jump_partition, jumps
    from .detent_width import lower_margin, profiles, witness
else:
    from detents import ticks
    from detent_width import block_partition, blocks
    from detent_width import CASES, jump_bound, jump_partition, jumps
    from detent_width import lower_margin, profiles, witness


class WidthTests(unittest.TestCase):
    def check_partition(self, n, k, q, chains, count=None):
        self.assertEqual(len(chains), count or comb(n, n//2))
        self.assertEqual(sorted(x for chain in chains for x in chain), list(range(1, 1 << n)))
        for chain in chains:
            self.assertTrue(chain)
            self.assertLess(len(chain), k)
            row = ticks(chain)  # Rejects any non-nested pair.
            self.assertLessEqual(sum(row.values()), q)
            for x in chain:
                # Every missing label costs more than all labels outside x.
                inside = [row.get(i, 0) for i in range(n) if x >> i & 1]
                self.assertGreater(min(inside), sum(row.values())-sum(inside))

    def test_frontiers(self):
        expected = [17, 31, 31, 49, 47, 71, 79, 111, 111, 159]
        for n, q in enumerate(expected, 6):
            width = comb(n, n//2)
            k = 1+((1 << n)-1+width-1)//width
            self.assertEqual(CASES[n, k][0], q)
        self.assertEqual(CASES[13, 7][0], 97)
        for (n, k), (q, *_) in CASES.items():
            with self.subTest(n=n, k=k):
                self.assertGreater(lower_margin(n, k), 0)
                chains = witness(n, k)
                self.assertEqual([tuple(map(int.bit_count, c)) for c in chains],
                                 list(profiles(n, k)))
                self.check_partition(n, k, q, chains)
                self.assertEqual(max(sum(ticks(c).values()) for c in chains), q)

    def test_jump_flow(self):
        for n in range(1, 13):
            ranks = [r for r in range(1, n+1) for _ in range(comb(n, r))]
            width = comb(n, n//2)
            pairs = set(zip(ranks, ranks[width:]))
            self.assertEqual(set(jumps(n)), pairs)
            self.assertTrue(all(sum(comb(n, r) for r in range(i, j+1)) > width
                                for i, j in pairs))
            k, q = jump_bound(n)
            self.assertLessEqual((k-2)*width, 2*len(ranks))
            chains = jump_partition(n)
            self.check_partition(n, k, q, chains)
            for c in chains:
                for x, y in zip(c, c[1:]):
                    self.assertIn((x.bit_count(), y.bit_count()), pairs)

    def test_bounds(self):
        self.assertEqual(jump_bound(13), (7, 575))
        self.assertEqual(jump_bound(100), (16, 205185023))

    def test_extra_readings(self):
        for n in range(2, 9):
            width, total = comb(n, n//2), (1 << n)-1
            for count in range(width+1, total+1):
                parts = blocks(n, count)
                length = max(b+1-a for a, b in parts)
                self.assertLess((length-1)*(count-width), total-width)
                price = (n+1)*2**(length-1)-1
                chains = block_partition(n, count)
                self.check_partition(n, length+1, price, chains, count)


if __name__ == "__main__":
    unittest.main()
