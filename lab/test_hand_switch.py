"""Independent command searches, omission trials and branch checks for Crown Key."""

from collections import Counter, deque
from itertools import combinations, product
import unittest

if __package__:
    from . import branch_slots
    from . import hand_switch as game
else:
    import branch_slots
    import hand_switch as game


def search(n, span, misses, ratchet=False, wing=None):
    """BFS every command. Mask j is the union of supports after at most j misses."""
    full = ((1 << n) - 1,) * (misses + 1)
    q = deque((x, full) for x in range(n))
    best = {s: (0, 1) for s in q}
    while q:
        x, masks = q.popleft()
        cost, count = best[x, masks]
        if x == 0 and masks[-1] == 1:
            return cost, count
        for step in (-1, 1):
            y = (x + span * step) % n
            after = []
            for j, mask in enumerate(masks):
                moved = mask
                if mask & (1 << x):
                    moved = (mask ^ (1 << x)) | (1 << y)
                after.append(moved | (masks[j - 1] if j else 0))
            targets = []
            if wing is None or step == wing:
                targets.append((x, tuple(after)))
            if not ratchet or step == 1:
                targets.append(((x + step) % n, masks))
            for target in targets:
                if target not in best:
                    q.append(target)
                    best[target] = cost + 1, count
                elif best[target][0] == cost + 1:
                    best[target] = cost + 1, best[target][1] + count
    return None


def survives(n, moves, h):
    for k in range(h):
        for holes in combinations(range(len(moves)), k):
            occupied = set(range(n))
            for i, (x, y) in enumerate(moves):
                if i not in holes and x in occupied:
                    occupied.remove(x)
                    occupied.add(y)
            if occupied != {0}:
                return False
    return True


def compare_seats(n, edges):
    states, rows = game.height_model(n, edges)
    upper = [game.catalan_copies(s) for s in states]
    kit = branch_slots.compile_kit(rows, 3, sum(upper))
    actual = Counter(kit.visible)
    return [actual[i] for i in range(len(states))], upper


class CrownKey(unittest.TestCase):
    def test_unrestricted_search(self):
        for misses, limit in enumerate((10, 8, 6)):
            for n in range(3, limit + 1):
                for d in range(1, (n + 1) // 2):
                    with self.subTest(n=n, d=d, misses=misses):
                        score = game.optimum(n, d, misses)
                        expected = None if score is None else (sum(score[:2]), score[2])
                        self.assertEqual(search(n, d, misses), expected)

    def test_entire_optimal_family(self):
        for n, d in ((3, 1), (7, 3), (8, 3), (11, 4)):
            for misses in range(3):
                clicks, tips, count = game.optimum(n, d, misses)
                scripts = {game.solve(n, d, misses, mirror, "".join(bits))
                           for bits in product("LR", repeat=misses + 1)
                           for mirror in (False, True)}
                self.assertEqual(len(scripts), count)
                for start, script in scripts:
                    self.assertEqual(len(script), clicks + tips)
                    self.assertIn((start, script.count(">"), script.count("<")),
                                  ((-d*d % n, 0, clicks), (d*d % n, clicks, 0)))
                    for k in range(misses + 1):
                        for holes in combinations(range(1, tips + 1), k):
                            self.assertEqual(game.replay(n, d, start, script, holes),
                                             (0, (n,) + (0,) * (n - 1)))

    def test_ratchet_and_missing_wing(self):
        for n, d in ((3, 1), (7, 1), (7, 2), (7, 3), (8, 3)):
            for misses in (0, 1):
                clicks, tips, count = game.optimum(n, d, misses)
                self.assertEqual(search(n, d, misses, True), (clicks + tips, count//2))
                for wing, step in ((1, d), (-1, n-d)):
                    self.assertEqual(search(n, d, misses, True, wing),
                                     (step * (n-1) + tips, 1))

    def test_published_and_failed_plays(self):
        self.assertEqual(game.solve(8, 3), (7, "L<<<L<<R<L<<<L<R<<L<<<"))
        mixed = game.solve(8, 3, 1, first="RL")
        self.assertEqual(mixed, (7, "RL<<<LL<<RR<LL<<<LL<RR<<LL<<<"))
        self.assertEqual(game.replay(8, 3, *mixed, omitted=(1, 2))[1][7], 1)
        self.assertIsNone(game.solve(8, 2))
        for bad in ((2, 1), (6, 3), (7, 0), (7, 2, -1)):
            with self.assertRaises(ValueError):
                game.solve(*bad)
        with self.assertRaises(ValueError):
            game.solve(7, 2, 1, first="L")
        with self.assertRaises(ValueError):
            game.replay(8, 3, *mixed, omitted=(15,))

    def test_layers_on_arbitrary_contacts(self):
        # Enumerate all tight unrestricted move lists on three sites.
        for h in (1, 2, 3):
            for places in combinations(range(2*h), h):
                for bits in product((False, True), repeat=2*h):
                    moves = []
                    for t, cross in enumerate(bits):
                        x = 1 if t in places else 2
                        moves.append((x, 3-x if cross else 0))
                    self.assertEqual(game.layered(3, moves, h), survives(3, moves, h))

    def test_catalan_boundary_on_every_four_site_graph(self):
        contacts = tuple(combinations(range(4), 2))
        for k in range(1, len(contacts)+1):
            for edges in combinations(contacts, k):
                counts, upper = compare_seats(4, edges)
                self.assertTrue(all(x <= y for x, y in zip(counts, upper)))
                dense = all(sum(x in e for e in edges) >= 2 for x in range(4))
                self.assertEqual(counts == upper, dense)

    def test_six_site_branch_gap(self):
        contacts = [(i, (i + 1) % 6) for i in range(6)]
        counts, upper = compare_seats(6, contacts)
        self.assertEqual((max(counts), max(upper)), (36, 42))
        self.assertEqual((sum(counts), sum(upper)), (1479, 1683))
        counts, upper = compare_seats(6, None)
        self.assertEqual(counts, upper)

    def test_every_six_site_clip_forest_reachable(self):
        n = 6
        initial = (1,) * n
        seen = {initial}
        q = deque(seen)
        while q:
            record = q.popleft()
            for x, tree in enumerate(record):
                if tree is None:
                    continue
                for y in ((x+1) % n, (x-1) % n):
                    moved = list(record)
                    moved[x] = None
                    moved[y] = tree if record[y] is None else (record[y], tree)
                    state = tuple(moved)
                    if state not in seen:
                        q.append(state)
                        seen.add(state)
        self.assertEqual(len(seen), 1683)
        _, rows = game.height_model(n, [(1, 0)])
        self.assertEqual(max(Counter(rows[0]).values()), n+1)

    def test_distinct_washers_unobserved_order(self):
        n = 4
        readings = tuple(product(range(n), repeat=n))
        index = {s: i for i, s in enumerate(readings)}
        rows = [tuple(index[tuple(y if i == x else i for i in s)] for s in readings)
                for x, y in product(range(n), repeat=2) if x != y]
        self.assertEqual(max(Counter(rows[0]).values()), 2**n)
        upper = [game.catalan_copies([s.count(i) for i in range(n)], labeled=True)
                 for s in readings]
        kit = branch_slots.compile_kit(rows, 3, sum(upper))
        actual = Counter(kit.visible)
        self.assertEqual([actual[i] for i in range(len(readings))], upper)
        self.assertEqual((max(upper), sum(upper)), (120, 1512))
        # Drop just the contact 0 <-> 1. Its lone named doubleton can now
        # lose a seat, even though the height bound remains tight everywhere.
        arcs = [(x, y) for x, y in product(range(n), repeat=2) if x != y]
        reduced = [row for row, pair in zip(rows, arcs) if set(pair) != {0, 1}]
        kit = branch_slots.compile_kit(reduced, 3, sum(upper))
        witness = index[0, 0, 2, 3]
        self.assertEqual((kit.visible.count(witness), upper[witness]), (1, 2))


if __name__ == "__main__":
    unittest.main()
