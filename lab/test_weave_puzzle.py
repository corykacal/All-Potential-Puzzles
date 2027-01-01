"""Compare relacing with direct cord traces and complete state searches."""
from heapq import heappush, heappop
from itertools import combinations, combinations_with_replacement, product
from math import inf
import unittest

if __package__:
    from .weave_puzzle import (bits, chain, connect, cord_kit, flood, from_steiner,
                               indices, interlace, lift, lit, loops, nullity, solve)
else:
    from weave_puzzle import (bits, chain, connect, cord_kit, flood, from_steiner,
                              indices, interlace, lift, lit, loops, nullity, solve)


def diagrams(n):
    """Every pairing of 2n marked points, canonical first-use labels."""
    word = [0]*(2*n)

    def place(a):
        if a > n:
            yield tuple(word)
            return
        i = word.index(0)
        word[i] = a
        for j in range(i+1, 2*n):
            if word[j] == 0:
                word[j] = a
                yield from place(a+1)
                word[j] = 0
        word[i] = 0
    yield from place(1)


def all_matrices(n):
    cells = list(combinations_with_replacement(range(n), 2))
    for selected in range(1 << len(cells)):
        rows = [0]*n
        for k in indices(selected):
            i, j = cells[k]
            rows[i] |= 1 << j
            rows[j] |= 1 << i
        yield tuple(rows)


def direct(rows, weights):
    """Test each candidate by trying every nonzero vector in its kernel."""
    legal = set()
    for mask in range(1 << len(rows)):
        z = mask
        while z and any((rows[i] & z).bit_count() % 2 for i in indices(mask)):
            z = (z-1) & mask
        if not z:
            legal.add(mask)
    queue = [(0, 0)]
    distances = {}
    while queue:
        d, x = heappop(queue)
        if x in distances:
            continue
        distances[x] = d
        for j, w in enumerate(weights):
            y = x ^ (1 << j)
            if y in legal and y not in distances:
                heappush(queue, (d+w, y))
    return distances, legal


class WeaveTests(unittest.TestCase):
    def test_cord_inventory(self):
        self.assertEqual(cord_kit(chain(3), 1), ("EH", "EE", "HH") + ("EH",)*9)
        for word in diagrams(4):
            for red in range(16):
                pieces = cord_kit(word, red)
                self.assertEqual(pieces.count("EE"), pieces.count("HH"))
                for i in range(8):
                    self.assertNotEqual(pieces[i-1][1], pieces[i][0])

    def test_connected_steiner_diagrams(self):
        trials = 0
        for word in diagrams(4):
            graph = interlace(word, 0)
            def connected(mask):
                vertices = set(indices(mask))
                reached = {min(vertices)}
                while True:
                    found = {j for i in reached for j in vertices if graph[i] >> j & 1}
                    if found <= reached:
                        return reached == vertices
                    reached.update(found)
            if not connected(15):
                continue
            for t in range(1, 16):
                trials += 1
                size = min(s.bit_count() for s in range(16) if not s & t and connected(t | s))
                lacing, red, goal = from_steiner(word, t)
                self.assertEqual(red.bit_count(), 1)
                self.assertEqual(loops(lacing, red, goal), 1)
                augmented = interlace(lacing, red)
                self.assertEqual({row for row in augmented[4:]}, {1 << i for i in indices(t)})
                plan = solve(augmented, goal)
                self.assertEqual(plan.price, 2*(t.bit_count()+size))
                self.assertTrue(connected(t | plan.helpers))
                # Compare using only literal end pairings and single-stitch steps.
                queue, distance, seen = [0], {0: 0}, {0}
                for x in queue:
                    if x == goal:
                        break
                    for i in range(len(augmented)):
                        y = x ^ (1 << i)
                        if y in seen:
                            continue
                        seen.add(y)
                        if loops(lacing, red, y) == 1:
                            queue.append(y)
                            distance[y] = distance[x]+1
                self.assertEqual(distance[goal], plan.price)
        self.assertEqual(trials, 405)

    def test_interval_ladders_for_the_source_reduction(self):
        # Local coordinates in Tong et al., Theorem 6.2, at offset zero.
        # Only alternating endpoints count. Nested intervals contribute no edge.
        def crosses(x, y):
            a, b = x
            c, d = y
            return a < c < b < d or c < a < d < b

        fixed = [(-j, 50*j-1) for j in range(1, 5)] + [(-5, 301), (-6, 0)]
        exits = [(12, 125), (62, 175), (3, 53), (116, 166),
                 (25, 201), (75, 221), (103, 241), (153, 261)]
        self.assertTrue(all(any(crosses(x, f) for f in fixed) for x in exits))
        # Precompute each ladder's cheapest way to join both of its
        # terminals (bits 1 and 4) to a chosen set of long connectors.
        prices = [4 + (m & 15).bit_count() for m in range(256)]
        for a in range(4):
            ladder = [(50*a+4*b+1, 50*a+4*b+7) for b in range(6)]
            self.assertFalse(any(crosses(x, f) for x in ladder for f in fixed))
            local = [bits([j+1 for j, y in enumerate(ladder) if crosses(x, y)], 6)
                     for x in ladder]
            touches = [bits([j+1 for j, y in enumerate(exits) if crosses(x, y)], 8)
                       for x in ladder]
            for m in range(256):
                leads = sum(1 << i for i, adj in enumerate(touches) if adj & m)
                prices[m] += min((s.bit_count()-2 for s in range(64)
                                  if s & 18 == 18 and flood(local, s, leads) == s),
                                 default=inf)
        self.assertEqual(min(prices), 14)
        # Lower bits encode P1, P2, N1, N2. Upper bits choose D in place of G.
        self.assertEqual({m for m, price in enumerate(prices) if price == 14},
                         {3 | (d << 4) for d in (12, 13, 14, 15)} |
                         {12 | (d << 4) for d in (3, 7, 11, 15)})

    def test_all_four_seam_diagrams(self):
        count = 0
        for word in diagrams(4):
            for red in range(16):
                rows = interlace(word, red)
                for x in range(16):
                    self.assertEqual(loops(word, red, x), 1+nullity(rows, x))
                    count += 1
        self.assertEqual(count, 26880)

    def test_exact_weighted_solver(self):
        for rows, weights in product(all_matrices(4), ((3, 1, 7, 2), (0, 0, 2, 0))):
            d, legal = direct(rows, weights)
            for x in range(16):
                plan = solve(rows, x, weights)
                self.assertEqual(plan.price if plan else inf, d.get(x, inf))
                if plan:
                    m = 0
                    for seam in plan.moves:
                        m ^= 1 << (seam-1)
                        self.assertIn(m, legal)
                    self.assertEqual(m, x)

    def test_zero_cost_helpers_still_need_moves(self):
        plan = solve(interlace(chain(3), 1), 48, (0, 0, 0, 0, 2, 1))
        self.assertEqual((plan.price, plan.helpers, len(plan.moves)), (3, 15, 10))

    def test_every_admissible_helper_set(self):
        for rows in all_matrices(4):
            for used in range(16):
                if flood(rows, used, lit(rows)) != used:
                    continue
                goal = used
                while True:
                    if not nullity(rows, goal):
                        script = lift(rows, goal, used ^ goal)
                        counts, x = [0]*4, 0
                        for seam in script:
                            x ^= 1 << (seam-1)
                            counts[seam-1] += 1
                            self.assertEqual(nullity(rows, x), 0)
                        self.assertEqual(x, goal)
                        self.assertEqual(counts, [2*((used >> i) & 1) - ((goal >> i) & 1)
                                                  for i in range(4)])
                    if not goal:
                        break
                    goal = (goal-1) & used

    def test_path_and_no_first_shortcut(self):
        for n in range(3, 20):
            word = chain(n-3)
            goal = bits([n-1, n], n)
            plan = solve(interlace(word, 1), goal)
            self.assertEqual(plan.moves, tuple(range(1, n+1))+tuple(range(n-2, 0, -1)))
            self.assertEqual(plan.price, 2*n-2)
            self.assertEqual(loops(word, 1, 1 << (n-2)), 2)
            mask = 0
            for v in plan.moves:
                mask ^= 1 << (v-1)
                self.assertEqual(loops(word, 1, mask), 1)
            self.assertEqual(mask, goal)

    def test_static_fit_can_be_impossible(self):
        word = (1, 1, 2, 3, 2, 3)
        self.assertEqual(loops(word, 1, 6), 1)
        self.assertIsNone(solve(interlace(word, 1), 6))
        self.assertIsNone(solve(interlace(word, 1), 2))
        six = (1, 2, 1, 3, 2, 4, 3, 4, 5, 6, 5, 6)
        self.assertEqual(loops(six, 1, 48), 1)
        self.assertIsNone(solve(interlace(six, 1), 48))

    def test_vertex_cover_and_terminal_dp(self):
        edges = list(combinations(range(1, 5), 2))
        for graph in range(1, 1 << len(edges)):
            pairs = [edges[i] for i in indices(graph)]
            optimum = min(v.bit_count() for v in range(2, 32, 2)
                          if all((v >> x | v >> y) & 1 for x, y in pairs))
            n = 5 + 2*len(pairs)
            rows = [31, 1, 1, 1, 1] + [0]*(n-5)
            representatives = list(range(5, n, 2))
            for i, (x, y) in zip(representatives, pairs):
                for j in (x, y, i+1):
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            goal = (1 << n)-32
            helpers = connect(rows, goal, (1,)*n, representatives)
            self.assertEqual(helpers.bit_count(), 1+optimum)
            plan = solve(rows, goal)
            self.assertEqual(plan.price, 2*(len(pairs)+1+optimum))

    def test_greedy_mistake_and_shared_helpers(self):
        word = chain(0)
        self.assertEqual(loops(word, 3, 1), 1)
        self.assertGreater(loops(word, 3, 1 ^ 2), 1)
        self.assertGreater(loops(word, 3, 1 ^ 4), 1)
        self.assertEqual(solve(interlace(word, 3), 7).moves, (2, 3, 1))
        shared = (1, 4, 3, 4, 2, 3, 1, 6, 5, 6, 2, 5)
        rows = interlace(shared, 1)
        self.assertEqual(solve(rows, 12).price + solve(rows, 48).price, 12)
        self.assertEqual(solve(rows, 60).price, 8)

    def test_many_incomparable_prices(self):
        k = 5
        word = chain(k, twins=True)
        n = 2*k+3
        goal = bits([n-1, n], n)
        rows = interlace(word, 1)
        pairs = set()
        for choice in product((0, 1), repeat=k):
            helpers = bits([1]+[2+2*i+b for i, b in enumerate(choice)], n)
            moves = lift(rows, goal, helpers)
            self.assertEqual(len(moves), 2*k+4)
            charges = tuple(sum(1 + sum((1 << i) for i in range(k)
                                         if label == 2+2*i+b) for label in moves) for b in (0, 1))
            pairs.add(charges)
        self.assertEqual(len(pairs), 2**k)
        self.assertEqual({sum(p) for p in pairs}, {2*(2*k+4)+2*(2**k-1)})

    def test_count_shortest_scripts_by_direct_clasp_traces(self):
        for twins in (False, True):
            for k in range(5):
                word = chain(k, twins)
                n = len(word)//2
                goal = bits([n-1, n], n)
                queue, depths, counts = [0], {0: 0}, {0: 1}
                for x in queue:
                    for i in range(n):
                        y = x ^ (1 << i)
                        if y not in depths:
                            if loops(word, 1, y) != 1:
                                continue
                            queue.append(y)
                            depths[y] = depths[x]+1
                            counts[y] = 0
                        if depths[y] == depths[x]+1:
                            counts[y] += counts[x]
                self.assertEqual(depths[goal], 2*k+4)
                self.assertEqual(counts[goal], 2**k if twins else 1)

    def test_reject_invalid_inputs(self):
        with self.assertRaises(ValueError):
            interlace((1, 2, 2, 3), 1)
        with self.assertRaises(ValueError):
            solve((3, 0), 1)
        with self.assertRaises(ValueError):
            lift((2, 1), 3, 0)
        with self.assertRaises(ValueError):
            from_steiner((1, 1, 2, 2), 3)
        with self.assertRaises(ValueError):
            from_steiner(chain(0), 0)
        with self.assertRaises(ValueError):
            solve((1,), 1, [-1])


if __name__ == "__main__":
    unittest.main()
