"""Independent permutation covers of all labelled simple rank-three geometries to size six."""
from collections import Counter
from itertools import combinations, permutations, product
import unittest

if __package__:
    from .ternary_orders import field_rank, normal_form, orders
else:
    from ternary_orders import field_rank, normal_form, orders


def bits(indices):
    return sum(1 << i for i in indices)


def spaces(n):
    """A family of long lines, no two sharing a pair, determines a linear space."""
    candidates = [(s, frozenset(combinations(s, 2))) for size in range(3, n)
                  for s in combinations(range(n), size)]
    pairs = frozenset(combinations(range(n), 2))

    def generate(start, remaining, lines):
        yield lines+tuple(bits(edge) for edge in sorted(remaining))
        for j in range(start, len(candidates)):
            s, edges = candidates[j]
            if edges <= remaining:
                yield from generate(j+1, remaining-edges, lines+(bits(s),))
    yield from generate(0, pairs, ())


def separation_masks(n, lines):
    all_bits = (1 << n)-1
    # One n-bit block per line, marking the points that must come before it.
    target = sum((all_bits ^ line) << (j*n) for j, line in enumerate(lines))

    def mask(row):
        result = 0
        for j, line in enumerate(lines):
            for x in row:
                if line >> x & 1:
                    break
                result |= 1 << (j*n+x)
        return result
    return target, mask


def direct(n, lines):
    """Test three-order feasibility without prescribing any supports or leader."""
    target, mask = separation_masks(n, lines)
    masks = {mask(row) for row in permutations(range(n))}
    maximal = []
    for a in sorted(masks, key=int.bit_count, reverse=True):
        if not any(a & b == a for b in maximal):
            maximal.append(a)
    options = {1 << i: [a for a in maximal if a >> i & 1]
               for i in range(target.bit_length()) if target >> i & 1}

    def solve(left, k):
        if not left:
            return True
        if not k or max((left & a).bit_count() for a in maximal)*k < left.bit_count():
            return False
        choices = min((v for bit, v in options.items() if bit & left), key=len)
        return any(solve(left & ~a, k-1) for a in choices)
    return solve(target, 3)


def verify(n, rank, rows):
    """For each flat, test that all omitted elements precede it somewhere."""
    full = (1 << n)-1
    for row in rows:
        assert sorted(row) == list(range(n))
    for subset in range(full+1):
        blocked = bits(i for i in range(n) if rank(subset | (1 << i)) == rank(subset))
        seen = blocked
        for row in rows:
            for i in row:
                if blocked >> i & 1:
                    break
                seen |= 1 << i
        if seen != full:
            return False
    return True


def units(n):
    return [tuple(int(i == j) for i in range(n)) for j in range(n)]


class TernaryOrders(unittest.TestCase):
    def check_model(self, n, rank, rows, p):
        self.assertTrue(verify(n, rank, rows))
        cols = normal_form(n, rank, tuple(row[0] for row in rows), p)
        other = field_rank(cols, p)
        for mask in range(1 << n):
            self.assertEqual(other(mask), rank(mask))

    def test_all_small_spaces(self):
        counts = Counter()
        for n in range(3, 7):
            for lines in spaces(n):
                def rank(s):
                    if s.bit_count() < 3:
                        return s.bit_count()
                    return 2 if any(s & line == s for line in lines) else 3

                rows = orders(n, rank)
                self.assertEqual(rows is not None, direct(n, lines), lines)
                if rows:
                    self.check_model(n, rank, rows, 7)
                counts[n, bool(rows)] += 1
        self.assertEqual(counts, {(3, True): 1, (4, True): 5, (5, True): 30,
                                  (5, False): 1, (6, True): 201, (6, False): 151})

    def test_based_ternary_plane(self):
        extras = [v for v in product(range(3), repeat=3) if sum(x > 0 for x in v) > 1
                  and next(x for x in v if x) == 1]
        self.assertEqual(len(extras), 10)
        count = 0
        for size in range(11):
            for extra in combinations(extras, size):
                n = 3+size
                rank = field_rank(units(3)+list(extra))
                rows = orders(n, rank, (0, 1, 2))
                if rows:
                    self.check_model(n, rank, rows, 3)
                    count += 1
        self.assertEqual(count, 42)

    def test_whirls_and_substitution(self):
        for m in range(2, 6):
            cols = units(m)+[tuple(2 if i < j else 1 for i in range(m)) for j in range(m)]
            rank = field_rank(cols)
            rows = orders(len(cols), rank, tuple(range(m)))
            self.check_model(len(cols), rank, rows, 5)
            # The old basis elements form the relaxed rim. Match the cyclic
            # indexing of the tied columns, starting with the all-ones point.
            rim = [tuple(int(j == i)-int(j == (i+1) % m) for j in range(m))
                   for i in range(m)]
            wheel = field_rank(rim+units(m))
            for mask in range(1 << (2*m)):
                self.assertEqual(rank(mask)-wheel(mask), int(mask == (1 << m)-1))
            with self.assertRaises(ValueError):
                normal_form(len(cols), rank, tuple(range(m)), 2)
        # Two successive nested children, tied cycle with a multi-child part,
        # and a disjoint coloop. Rescale a coordinate.
        cols = units(7)+[(2,1,0,0,0,0,0), (2,1,1,0,0,0,0),
                         (2,1,1,1,1,1,0), (1,2,2,1,1,1,0), (1,2,2,2,2,1,0)]
        rank = field_rank(cols)
        self.check_model(len(cols), rank, orders(len(cols), rank, tuple(range(7))), 5)

    def test_ties_and_nesting(self):
        line = units(2)+[(1, i) for i in range(1, 5)]
        self.check_model(6, field_rank(line, 5), orders(6, field_rank(line, 5)), 5)
        larger = units(3)+[(1,1,0)]+[(1,1,i) for i in range(1,5)]
        oracle = field_rank(larger, 5)
        self.check_model(8, oracle, orders(8, oracle, (0,1,2)), 7)
        with self.assertRaises(ValueError):
            normal_form(6, field_rank(line, 5), (0, 1), 3)
        nested = field_rank(units(3)+[(1,1,0), (1,2,1)])
        self.assertIsNone(orders(5, nested, (0,1,2)))
        self.check_model(5, nested, orders(5, nested), 3)
        many = field_rank(units(3)+[(1,1,1), (2,1,1), (1,2,1), (1,1,2)])
        self.assertIsNone(orders(7, many))
        # Tied columns with three different ratios and an incompatible split.
        self.assertIsNone(orders(5, field_rank(units(3)+[(1,1,1), (1,2,3)], 5), (0,1,2)))
        bad = units(4)+[(1,1,1,1), (2,2,1,1), (1,2,2,1)]
        self.assertIsNone(orders(7, field_rank(bad), (0,1,2,3)))

    def test_three_disks(self):
        cols = units(3)+[(1,1,1), (2,1,1), (2,2,1)]
        bars = [(4,0,0), (0,4,0), (0,0,4), (3,2,1), (1,3,2), (2,1,3)]
        rank = field_rank(cols)
        for subset in range(64):
            flat = bits(i for i in range(6) if rank(subset | (1 << i)) == rank(subset))
            levels = [max((b[j] for i, b in enumerate(bars) if flat >> i & 1), default=0)
                      for j in range(3)]
            self.assertEqual(bits(i for i, b in enumerate(bars)
                                  if all(x <= y for x, y in zip(b, levels))), flat)
        self.assertEqual(rank(bits([3,4,5])), 3)
        costs = []
        for times in product(range(3), repeat=6):
            goal = tuple(sum(t*c[j] for t, c in zip(times, cols)) % 3 for j in range(3))
            if goal == (0,1,1):
                clicks = sum(max(b[j] for t, b in zip(times, bars) if t) for j in range(3))
                costs.append((clicks, sum(times)))
        self.assertEqual(min(costs), (7,3))
        self.assertEqual(min(costs, key=lambda c: c[::-1]), (8,2))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            field_rank([(1,)], 4)
        with self.assertRaises(ValueError):
            orders(2, field_rank([(1,), (2,)]))
        with self.assertRaises(ValueError):
            orders(2, field_rank(units(2)), (0,0))


if __name__ == "__main__":
    unittest.main()
