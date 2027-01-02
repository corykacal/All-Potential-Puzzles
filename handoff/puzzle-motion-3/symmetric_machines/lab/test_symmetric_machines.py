import unittest
from itertools import permutations, product

from symmetric_machines import (
    cliques, euler, flood, graph_rule, home_moves, home_plays, invariant, jams, legal_poses,
    levers_legal, nonempty, ring_rule, row_rule, sides_machine, sides_poses, square_rule, steps,
    subdivide, symmetries)

PENTAGON = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
HOUSES = [(u, v) for u in range(3) for v in range(3, 6)]


def good_poses(k, m, fits, on):
    return [p for p in legal_poses(k, m, fits) if any(x in on for x in p)]


class Gates(unittest.TestCase):
    def test_row(self):
        for k in range(2, 7):
            jams(k, k + 1, row_rule, {0}, nonempty(k))
            self.assertTrue(all(invariant(k, k + 1, row_rule, g) for g in permutations(range(k))))

    def test_row_with_fewer_places_fails(self):
        for k in range(3, 6):
            with self.assertRaises(AssertionError):
                jams(k, k, row_rule, {0}, nonempty(k))

    def test_ring(self):
        for k in range(2, 8):
            n, stuck = jams(k, 4, ring_rule(k), {0}, nonempty(k))
            self.assertEqual(stuck, 2)
            turn = [(i + 1) % k for i in range(k)]
            self.assertTrue(invariant(k, 4, ring_rule(k), turn))

    def test_square(self):
        self.assertEqual(jams(4, 3, square_rule, {2}, nonempty(4)), (39, 0))
        for g in ([1, 2, 3, 0], [3, 2, 1, 0]):
            self.assertTrue(invariant(4, 3, square_rule, g))

    def test_levers(self):
        # two-place switches and three hidden levers, no jam, all six symmetries
        legal = {p for p in product(*[range(2)] * 3, *[range(3)] * 3) if levers_legal(p)}
        self.assertFalse(any(p[:3] == (0, 0, 0) for p in legal))
        for s in product(range(2), repeat=3):
            over = {p for p in legal if p[:3] == s}
            if not any(s):
                continue
            first = min(over)
            self.assertEqual(flood(first, 3, legal, lambda q: q[:3] == s), over)
            for i in range(3):
                t = s[:i] + (1 - s[i],) + s[i + 1:]
                if any(t):
                    self.assertTrue(any(t + p[3:] in legal for p in over))
        ends = ((0, 1), (1, 2), (2, 0))
        for g in permutations(range(3)):
            for p in legal:
                t, h = [0] * 3, [0] * 3
                for i in range(3):
                    t[g[i]] = p[i]
                    a, b = g[ends[i][0]], g[ends[i][1]]
                    if (a, b) in ends:
                        h[ends.index((a, b))] = p[3 + i]
                    else:
                        h[ends.index((b, a))] = 2 - p[3 + i]
                self.assertIn(tuple(t + h), legal)

    def test_three_bars_alone_cannot(self):
        # every rotation rule of three bars with three places and every set of places that are on
        k, m = 3, 3
        poses = list(product(range(m), repeat=k))
        for r in range(1 << m * m):
            legal = {p for p in poses if all(r >> p[i] * m + p[i - 2] & 1 for i in range(k))}
            for on in range(1, (1 << m) - 1):
                read = {p: tuple(on >> x & 1 for x in p) for p in legal}
                if any(not any(s) for s in read.values()) or len(set(read.values())) < 7:
                    continue
                whole = True
                for s in set(read.values()):
                    over = {p for p in legal if read[p] == s}
                    whole &= flood(min(over), m, legal, lambda q: read[q] == s) == over
                if not whole:
                    continue
                change = {(read[p], read[q]) for p in legal for _, q in steps(p, m, legal)}
                want = sum(1 for s in product(range(2), repeat=3) for i in range(3)
                           if any(s) and any(s[:i] + (1 - s[i],) + s[i + 1:]))
                self.assertLess(sum(a != b for a, b in change), want)


class Graphs(unittest.TestCase):
    def test_full_symmetry(self):
        four = (4, [(0, 1), (1, 2), (2, 0), (2, 3)])
        for n, edges in ((5, PENTAGON), (4, [(0, 1), (0, 2), (0, 3)]), (6, HOUSES),
                         subdivide(3, [(0, 1), (1, 2), (2, 0)]), (4, [(0, 1), (2, 3)])):
            group = symmetries(n, edges)
            rule = graph_rule(edges)
            jams(n, n + 1, rule, {0}, cliques(n, edges))
            self.assertTrue(all(invariant(n, n + 1, rule, g) for g in group))
        self.assertEqual(len(symmetries(6, HOUSES)), 72)
        n, edges = subdivide(*four)
        self.assertEqual(len(symmetries(n, edges)), 2)

    def test_ring_keeps_shape(self):
        for n, edges in ((5, PENTAGON), (4, [(0, 1), (0, 2), (0, 3)]), (6, HOUSES)):
            rule = graph_rule(edges, ring_rule(n))
            jams(n, 4, rule, {0}, cliques(n, edges))
            self.assertEqual(euler(n, 4, rule, good_poses(n, 4, rule, {0})), n - len(edges))
        # the row has (n-2)! passages for each of the two halves of a move
        rule = graph_rule(PENTAGON)
        self.assertEqual(euler(5, 6, rule, good_poses(5, 6, rule, {0})), 5 + 5 - 10 * 6)

    def test_sides(self):
        path = (3, [(0, 1), (1, 2)], [(0, 1, 2), (2, 1, 0)])
        square = (4, [(0, 1), (1, 2), (2, 3), (3, 0)], [(0, 1, 2, 3), (2, 3, 0, 1)])
        for n, edges, group in (path, square):
            bars, top, alone, fits = sides_machine(n, edges, group)
            poses = set(sides_poses(bars, alone, fits))
            for g in group:
                to = [bars.index((tuple(g[x] for x in a), g[v])) for a, v in bars]
                for p in poses:
                    q = [0] * len(p)
                    for i, x in enumerate(p):
                        q[to[i]] = x
                    self.assertIn(tuple(q), poses)

            def read(p):
                return frozenset(bars[i][1] for i, x in enumerate(p) if x == top(bars[i]))
            cells = {frozenset([v]) for v in range(n)} | {frozenset(e) for e in edges}
            over = {}
            for p in poses:
                over.setdefault(read(p), []).append(p)
            self.assertEqual(set(over), cells)
            for s, ps in over.items():
                self.assertEqual(len(flood(ps[0], 4, poses, lambda q: read(q) == s)), len(ps))
                seen = {read(q) for p in ps for _, q in steps(p, 4, poses)} - {s}
                self.assertEqual(seen, {t for t in cells if t < s or s < t})


class Ring(unittest.TestCase):
    def test_home(self):
        for k in range(3, 8):
            n, plays, dist = home_plays(k)
            self.assertEqual((n, len(plays)), (4 * k - 5, k))
            self.assertEqual(len(dist), 3 ** k + (-1) ** k - 1)
            self.assertLess(max(p.count(0) for p in dist), k)
            first = plays[0]
            turned = {tuple(p[i:] + p[:i] for p in first) for i in range(k)}
            self.assertEqual(turned, {tuple(w) for w in plays})

    def test_home_trap(self):
        # three of five can be home with no way on unless one of them comes back
        p = (0, 0, 2, 0, 2)
        dist = home_plays(5)[2]
        self.assertIn(p, dist)
        todo, seen = [p], {p}
        while todo:
            for _, q in home_moves(todo.pop()):
                if q.count(0) >= 3 and q not in seen:
                    seen.add(q)
                    todo.append(q)
        self.assertLess(max(q.count(0) for q in seen), 4)


if __name__ == '__main__':
    unittest.main()
