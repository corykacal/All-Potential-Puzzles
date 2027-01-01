"""Independent flat and key checks for Long Clasp."""
from itertools import combinations, product
import unittest

if __package__:
    from .flat_orders import coordinates, flats
    from .flat_puzzle import Play, audit, bank, play, prices, solve, stats
else:
    from flat_orders import coordinates, flats
    from flat_puzzle import Play, audit, bank, play, prices, solve, stats


class LongClaspTests(unittest.TestCase):
    def test_unscheduled_caps_need_not_be_closed(self):
        keys = bank(2)
        self.assertIsNone(audit(2, keys))
        free = {k.toggle for k in keys if k.needs[1] <= 1 and k.needs[0] <= 2}
        self.assertEqual(free, {1, 3})
        self.assertIn(2, coordinates(sorted(free)))

    def test_start_and_shortcut(self):
        keys = bank(6)
        self.assertEqual(stats(keys), (6, 22, 4))
        self.assertEqual(solve(6, 18), Play(10, 3, ("T2", "T3", "T4"), (1, 1, 3, 3, 1, 1)))
        self.assertEqual(play(keys, [1, 4])[1].clicks, 12)
        # At a budget of nine, exhaust every legal bar position and every
        # combination of its free buttons by computing the whole span.
        def visit(levels, left):
            i = len(levels)
            if i == 6:
                free = [k.toggle for k in keys
                        if all(x <= y for x, y in zip(k.needs, levels))]
                self.assertNotIn(18, coordinates(free))
                return
            for h in range(min(left, max(k.needs[i] for k in keys))+1):
                visit(levels+[h], left-h)
        visit([], 9)

    def test_all_flat_requests(self):
        for n in range(1, 6):
            closed = flats([k.toggle for k in bank(n)])
            for extra in range(n):
                keys = bank(n, extra)
                self.assertIsNone(audit(n, keys))
                for request in closed:
                    _, p = play(keys, [i for i, k in enumerate(keys) if k.toggle in request])
                    active = {k.toggle for k in keys
                              if all(x <= y for x, y in zip(k.needs, p.levels))}
                    self.assertEqual(active, request)

    def test_missing_contact(self):
        keys = list(bank(6))
        keys[8] = keys[8]._replace(needs=(0, 1, 1, 1, 1, 1))
        self.assertIsNotNone(audit(6, keys))

    def test_one_click_bar_capacity(self):
        # Every possible one-click bar on the entire rank-four space.
        # The bit mask for a functional lists its positive nonzero columns.
        positive = [sum(1 << (x-1) for x in range(1, 16) if (x & f).bit_count() % 2)
                    for f in range(1, 16)]
        for bar in range(1, 1 << 15):
            pairs = bar.bit_count() * sum(bar & p == bar for p in positive)
            self.assertLessEqual(pairs, 8)

    def test_minimum_contacts_and_height_at_rank(self):
        # Independently search every basis and its laminar support chains.
        for n in range(2, 8):
            keys = bank(n)
            items = [k.toggle for k in keys]
            possible = []
            for basis in combinations(items, n):
                c = coordinates(basis)
                if len(c) < 2**n:
                    continue
                if any(c[x] & c[y] not in (0, c[x], c[y]) for x, y in combinations(items, 2)):
                    continue
                totals = [sum((c[x] >> i) & 1 for x in items) for i in range(n)]
                possible.append((sum(totals), max(totals)))
            self.assertEqual(min(x for x, _ in possible), 3*n-2+(n-1)**2//4)
            self.assertEqual(min(y for _, y in possible), 1+(n+1)//2)
            self.assertEqual(stats(keys)[1:], min(possible))

    def test_every_cut_count(self):
        for n in range(2, 17):
            for extra in range(n):
                keys = bank(n, extra)
                self.assertIsNone(audit(n, keys))
                a, b = divmod(n, extra+1)
                waste = b*(a*a//4) + (extra+1-b)*((a-1)**2//4)
                self.assertEqual(stats(keys)[:2], (n+extra, 3*n-extra-2+waste))

    def test_shortest_bar_vs_fewest_contacts(self):
        # Add 0-1-8 and 1-8-9 triangles to the octagon.
        edges = [(i, (i+1) % 8) for i in range(8)] + [(0, 8), (1, 8), (1, 9), (8, 9)]
        items = [(1 << i) | (1 << j) for i, j in edges]
        profiles = []
        for basis in combinations(items, 9):
            c = coordinates(basis)
            if len(c) < 512:
                continue
            if any(c[x] & c[y] not in (0, c[x], c[y]) for x, y in combinations(items, 2)):
                continue
            lengths = [sum((c[x] >> i) & 1 for x in items) for i in range(9)]
            profiles.append((sum(lengths), max(lengths)))
        self.assertCountEqual(profiles, [(23, 4)]*7 + [(27, 3)] + [(33, 4)]*2)

    def test_chain_or_singles(self):
        for m in range(2, 7):
            for q in range(1, m):
                target = (1 << (m-q-1)) | (1 << (m+q))
                p = solve(2*m, target)
                solo, chain = prices(m, q)
                self.assertEqual(p[:2], (min(solo, chain), 2 if solo <= chain else 2*q+1))
        for q in range(2, 202, 2):
            solo, chain = prices(q+(q+4)//2, q)
            self.assertEqual(solo-chain, 4)

    def test_seven_bar_obstruction(self):
        # Three disjoint triangles are forced at sixteen contacts. Try each
        # unled member, remaining leader and triple of contacts. Breaking
        # ties in favour of the designated leader only helps the strict test.
        triangles = ((0, 1, 6), (2, 3, 8), (4, 5, 10))
        keys = bank(6)
        self.assertEqual([stats(bank(6, k))[1] for k in range(6)], [22, 17, 14, 13, 12, 11])
        for chosen in product(*triangles):
            for spare, last in ((7, 9), (9, 7)):
                rows = [[leader, v] for group, v in zip(triangles, chosen)
                        for leader in group if leader != v] + [[spare]]
                for triple in combinations(range(7), 3):
                    weights = [[0]*7 for _ in keys]
                    for j, row in enumerate(rows):
                        for position, button in enumerate(row):
                            weights[button][j] = 3-position
                        if j in triple:
                            weights[last][j] = 1
                    trial = [k._replace(needs=tuple(w)) for k, w in zip(keys, weights)]
                    self.assertIsNotNone(audit(6, trial))

    def test_bad_inputs(self):
        for args in [(0, 0), (4, -1), (4, 4)]:
            with self.assertRaises(ValueError):
                bank(*args)
        with self.assertRaises(ValueError):
            prices(3, 3)


if __name__ == "__main__":
    unittest.main()
