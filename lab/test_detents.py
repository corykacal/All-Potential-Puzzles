"""Compare the chain search with a direct exhaustive integer meter search."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import unittest

if __package__:
    from .detents import apparatus, partition, settings, ticks
    from .test_face_meters import below, complexes
else:
    from detents import apparatus, partition, settings, ticks
    from test_face_meters import below, complexes


def direct(n, total):
    """All serviceable principal exclusions indexed by the cheapest row span."""
    def rows(d, left):
        if not d:
            yield ()
        else:
            for v in range(left+1):
                for suffix in rows(d-1, left-v):
                    yield (v,)+suffix

    costs = {}
    for row in rows(n, total):
        scores = [sum(w for j, w in enumerate(row) if f >> j & 1) for f in range(1 << n)]
        # Include zero as the least admissible threshold. Test against every
        # required passing trial, including labels far outside the face.
        serves = [f for f in range(1, 1 << n)
                  if all(scores[a] < scores[f] for a in range(1 << n) if a & f != f)]
        for length in range(1, len(serves)+1):
            for family in combinations(serves, length):
                costs[family] = min(costs.get(family, total+1), sum(row))
    return costs


def cover_size(n, k, q, costs):
    masks = [sum(1 << (f-1) for f in family) for family, price in costs.items()
             if len(family) < k and price <= q]

    @lru_cache(None)
    def need(todo):
        if not todo:
            return 0
        return 1+min(need(todo & ~m) for m in masks if m & (todo & -todo))

    return need((1 << ((1 << n)-1))-1)


class DetentTests(unittest.TestCase):
    def test_direct_integer_search(self):
        for n, count in enumerate((1, 5, 25, 149), 1):
            costs = direct(n, (1 << n)-1)
            self.assertEqual(len(costs), count)
            for chain, price in costs.items():
                self.assertEqual(sum(ticks(chain).values()), price)
            for k in range(2, n+2):
                for q in range(n, 1 << n):
                    plan = partition(n, k, q)
                    self.assertEqual(len(plan), cover_size(n, k, q, costs))
                    self.assertEqual(sorted(f for c in plan for f in c), list(range(1, 1 << n)))
                    for chain in plan:
                        self.assertLess(len(chain), k)
                        self.assertLessEqual(costs[chain], q)

    def test_five_labels(self):
        for k, q, count in [(4, 31, 11), (6, 16, 11), (5, 17, 10)]:
            plan = partition(5, k, q)
            self.assertEqual(len(plan), count)
            self.assertEqual(sorted(f for c in plan for f in c), list(range(1, 32)))
            self.assertTrue(all(len(c) < k and sum(ticks(c).values()) <= q for c in plan))

    def test_solid(self):
        plan = partition(4, 4, 8)
        model = apparatus(4, plan)
        levels = [set() for _ in plan]
        bills = {}
        for f in range(1, 16):
            u = [F(f >> j & 1, f.bit_count()) for j in range(4)]
            path = model.canonical(u)
            bills[f] = model.bill(path)
            if f in (3, 15):
                self.assertTrue(model.contains_path(path))
        for facets in complexes(4):
            limit = settings(model, plan, facets)
            for values, b in zip(levels, limit[2:], strict=True):
                values.add(b)
            for f, bill in bills.items():
                self.assertEqual(below(bill, limit), any(f & a == f for a in facets))
        self.assertEqual([len(x) for x in levels], [len(c)+1 for c in plan])

    def test_impossible(self):
        for args in [(4, 1, 5), (4, 6, 3), (0, 2, 2)]:
            with self.assertRaises(ValueError):
                partition(*args)
        with self.assertRaises(ValueError):
            ticks((1, 2))


if __name__ == "__main__":
    unittest.main()
