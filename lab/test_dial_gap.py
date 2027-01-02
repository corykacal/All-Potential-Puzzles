"""Finite instances of the count and coding arguments in research/spaces/dial_gap.md."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
import unittest


def allocate(shares, length):
    """Stream -1 is for the puzzle. Other streams are marked scalars."""
    if sum(shares) != 1 or min(shares) < 0:
        raise ValueError("Nonnegative shares must sum to one")
    fast = [i for i, s in enumerate(shares) if s]
    slow = [-1] + [i for i, s in enumerate(shares) if not s]
    counts = [0]*len(shares)
    for r in range(1, length+1):
        root = isqrt(r)
        if root*root == r:
            yield slow[(root-1) % len(slow)]
        else:
            i = min(fast, key=lambda x: F(counts[x]+1)/shares[x])
            counts[i] += 1
            yield i


def puzzle_bits(beta, level):
    """Exact max(0, floor(beta*l - 3 log2(l+1))) for a rational beta."""
    a, b = beta.numerator, beta.denominator
    ceil_log = ((level+1)**(3*b)-1).bit_length()
    return max(0, (a*level-ceil_log)//b)


def tree_bits(occupied, radix, depth):
    """Occupancy bits for a tree of depth-character cell addresses."""
    return [int(any(z[:k] == prefix for z in occupied))
            for k in range(1, depth+1)
            for prefix in product(range(radix), repeat=k)]


def read_leaf(bits, address, radix):
    node = 0
    leaf = []
    for request in address:
        children = bits[node*radix:(node+1)*radix]
        if not any(children) or children[request]:
            child = request
        else:
            child = children.index(1)
        leaf.append(child)
        node = node*radix+child+1
    return tuple(leaf)


class DialGap(unittest.TestCase):
    def test_one_meter_births(self):
        for final in range(20):
            d = final+2
            for t in range(final+1):
                cap = 6*d+2*t+1
                self.assertLess(cap+1, 12*d)
                for b in range(final+1):
                    roof = 3*d+b
                    self.assertEqual(2*roof <= cap-1, b <= t)
                    self.assertEqual(2*roof < cap+1, b <= t)
                    if b <= t:
                        self.assertLessEqual((cap+1-2*roof)//2, final+1)

    def test_shaft_straightening(self):
        # Exhaust half-tick progress and running maxima across all seam types.
        for d in range(2, 10):
            roof = 3*d
            seams = [0, d, 2*d, roof, 2*roof]
            delay = d-1

            def straighten(x):
                for a, b in zip(seams, seams[1:]):
                    if x <= b:
                        return a + max(0, x-a-delay)*F(b-a, b-a-delay)
                raise AssertionError("Progress above endpoint")

            for i in range(4*roof+1):
                s = F(i, 2)
                for j in range(i, min(i+2*delay, 4*roof+1)):
                    target = straighten(F(j, 2))
                    if s in seams:
                        self.assertEqual(target, s)
                    else:
                        lo = max(x for x in seams if x < s)
                        hi = min(x for x in seams if x > s)
                        self.assertTrue(lo <= target <= hi)
            for i in range(2*delay):
                self.assertEqual(straighten(F(i, 2)), 0)
                self.assertEqual(straighten(2*roof), 2*roof)

    def test_all_two_level_scalar_puzzles_and_two_marks(self):
        leaves = list(product(range(2), repeat=2))
        schedule = list(allocate([F(2, 3), F(1, 3)], 36))
        examples = 0
        for mask in range(1, 1 << len(leaves)):
            chosen = {x for j, x in enumerate(leaves) if (mask >> j) & 1}
            for a, b in product(chosen, repeat=2):
                streams = {-1: iter(tree_bits(chosen, 2, 2)), 0: iter(a), 1: iter(b)}
                code = [next(streams[i], 0) for i in schedule]
                recovered = {i: tuple(u for j, u in zip(schedule, code) if i == j)
                             for i in streams}
                marks = recovered[0][:2], recovered[1][:2]
                self.assertEqual(marks, (a, b))
                fiber = {read_leaf(recovered[-1], leaf, 2) for leaf in leaves}
                self.assertEqual(fiber | set(marks), chosen)
                examples += 1
        self.assertEqual(examples, 80)
        self.assertEqual(read_leaf([0]*6, (1, 0), 2), (1, 0))

    def test_deadlines(self):
        shares = (F(1, 6), F(1, 2), F(0), F(1, 3))
        counts = dict.fromkeys(range(-1, len(shares)), 0)
        for l, index in enumerate(allocate(shares, 1024), 1):
            counts[index] += 1
            fast = l-isqrt(l)
            self.assertEqual(counts[-1]+counts[2], isqrt(l))
            for i, share in enumerate(shares):
                if share:
                    self.assertGreaterEqual(counts[i], int(share*fast))
        with self.assertRaises(ValueError):
            list(allocate([F(1, 2)], 5))

    def test_exact_holder_schedule(self):
        for beta in (F(1, 5), F(1, 2), F(4, 5)):
            prev = 0
            for l in range(1, 513):
                filled = puzzle_bits(beta, l)
                self.assertIn(filled-prev, (0, 1))
                prev = filled
                for d in (1, 2, 6):
                    # Compare 2^(-point_bits) <= 4 * gap^(alpha) exactly.
                    alpha = (1-beta)/d
                    a, b = alpha.numerator, alpha.denominator
                    gap_denom = (1 << (l+1))*(l+1)*(l+2)
                    point_bits = (l-filled)//d
                    if filled:
                        self.assertLessEqual(gap_denom**a, 1 << ((point_bits+2)*b))
            self.assertGreater(prev, 0)

    def test_separated_requests(self):
        # Scalar dial, two markers. Grid subsets vary far from the marks.
        cases = []
        for mask in range(8):
            chosen = {3*i for i in range(3) if mask >> i & 1}
            for pair in product([10, 12, 14], repeat=2):
                cases.append((chosen | set(pair), pair))
        for (x, u), (y, v) in combinations(cases, 2):
            mark = max(abs(a-b) for a, b in zip(u, v))
            hausdorff = max(max(min(abs(a-b) for b in t) for a in s)
                            for s, t in ((x, y), (y, x)))
            self.assertTrue(mark > 1 or hausdorff > 1)

    def test_pair_count(self):
        # At r=2b+1, a cyclic choice wins exactly b pairs for each point.
        for b in range(1, 13):
            r = 2*b+1
            counts = [0]*r
            for i, j in combinations(range(r), 2):
                counts[i if j-i <= b else j] += 1
            self.assertEqual(counts, [b]*r)
            self.assertGreater((r+1)*r//2, (r+1)*b)


if __name__ == '__main__':
    unittest.main()
