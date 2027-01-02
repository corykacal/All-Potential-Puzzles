"""Checks the theorems on corner contacts by flooding the poses of small machines."""
import random
import unittest
from itertools import combinations, permutations, product

from corner_contacts import (bars_of, closed, corners_of, cut_by_corners, flood, greedy, hits, is_median, legal_poses,
                             median, pieces, steps, studs_of, surrounded, trap)


def compositions(total):
    if total == 0:
        yield ()
    for first in range(1, total + 1):
        for rest in compositions(total - first):
            yield (first,) + rest


class OneContact(unittest.TestCase):
    def test_every_contact_of_two_short_bars(self):
        """Greedy play never gets stuck, medians stay inside and corners cut the piece out: all three or none."""
        seen = {True: 0, False: 0}
        for m, n in ((2, 2), (2, 3), (3, 3), (2, 4), (2, 5), (3, 4)):
            grid = list(product(range(m), range(n)))
            for bits in range(2 ** len(grid)):
                cells = {c for k, c in enumerate(grid) if bits >> k & 1}
                poses = set(grid) - cells
                parts = list(pieces(poses))
                for piece in parts:
                    easy = trap(piece) is None
                    self.assertEqual(easy, closed(piece))
                    self.assertEqual(easy, cut_by_corners((m, n), piece))
                    self.assertEqual(easy, not surrounded(piece, {(0, 1): cells}))
                if len(parts) == 1:
                    self.assertEqual(easy, corners_of(m, n, cells) is not None)
                    seen[easy] += 1
        self.assertTrue(seen[True] > 100 and seen[False] > 100)

    def test_the_smallest_trap(self):
        """No machine with four positions in all has a trap.  With five there is one, up to turning the short bar."""
        for total in range(1, 6):
            found = set()
            for sizes in compositions(total):
                if list(sizes) != sorted(sizes):
                    continue
                pairs = list(combinations(range(len(sizes)), 2))
                cells = [(pair, c) for pair in pairs for c in product(range(sizes[pair[0]]), range(sizes[pair[1]]))]
                if len(cells) > 10:
                    continue  # five bars with one position, one pose
                for bits in range(2 ** len(cells)):
                    studs = {}
                    for k, (pair, c) in enumerate(cells):
                        if bits >> k & 1:
                            studs.setdefault(pair, set()).add(c)
                    poses = legal_poses(sizes, studs)
                    if any(trap(piece) for piece in pieces(poses)):
                        found.add((sizes, tuple(sorted((k, tuple(sorted(v))) for k, v in studs.items()))))
            self.assertEqual(found, set() if total < 5 else
                             {((2, 3), (((0, 1), ((x, 1),)),)) for x in (0, 1)})
        poses = legal_poses((2, 3), {(0, 1): {(0, 1)}})
        self.assertEqual(flood(poses, (0, 0))[0, 2], 4)


class ManyBars(unittest.TestCase):
    def test_random_machines(self):
        """The same three properties on every piece of machines with three and four bars."""
        rng, seen = random.Random(4), {True: 0, False: 0}
        for _ in range(500):
            sizes = [rng.choice((2, 3, 3, 4)) for _ in range(rng.choice((3, 3, 4)))]
            if len(sizes) == 4:
                sizes = [min(s, 3) for s in sizes]
            studs = {}
            for i, j in combinations(range(len(sizes)), 2):
                cells = list(product(range(sizes[i]), range(sizes[j])))
                ends = [(x, y) for x, y in cells if x in (0, sizes[i] - 1) and y in (0, sizes[j] - 1)]
                studs[i, j] = set(rng.sample(ends, rng.choice((0, 1, 1, 2))))
                if rng.random() < .25:
                    studs[i, j].add(rng.choice(cells))
            for piece in pieces(legal_poses(sizes, studs)):
                if len(piece) > 60:
                    continue
                easy = trap(piece) is None
                self.assertEqual(easy, closed(piece))
                self.assertEqual(easy, cut_by_corners(sizes, piece))
                self.assertEqual(easy, not surrounded(piece, studs))
                seen[easy] += len(piece) > 3
        self.assertTrue(seen[True] > 60 and seen[False] > 60)

    def test_greedy_play_is_right(self):
        rng, yes, no = random.Random(5), 0, 0
        for _ in range(250):
            n = rng.choice((2, 3, 4, 5))
            sizes = [rng.randint(2, 5 if n < 5 else 3) for _ in range(n)]
            corners = []
            for _ in range(rng.randint(1, 2 * n)):
                i, j = rng.sample(range(n), 2)
                u, a, v, b = rng.random() < .5, rng.randrange(sizes[i]), rng.random() < .5, rng.randrange(sizes[j])
                corners.append((i, u, a, j, v, b))
                if rng.random() < .2:  # the opposite corner, which cuts the poses in two
                    corners.append((i, not u, a - 1 if u else a + 1, j, not v, b - 1 if v else b + 1))
            poses = legal_poses(sizes, studs_of(sizes, corners))
            self.assertEqual(poses, {p for p in product(*map(range, sizes)) if not any(hits(c, p) for c in corners)})
            if not poses:
                continue
            start = rng.choice(sorted(poses))
            far = flood(poses, start)
            away = sorted(poses - set(far))
            for goal in rng.sample(sorted(far), min(12, len(far))) + rng.sample(away, min(8, len(away))):
                play, tests = greedy(sizes, corners, start, goal)
                total = sum(abs(x - y) for x, y in zip(start, goal))
                self.assertLessEqual(tests, n * total)
                if goal not in far:
                    self.assertIsNone(play)
                    no += 1
                    continue
                self.assertEqual((far[goal], len(play)), (total, total))
                p = start
                for i in play:
                    p = p[:i] + (p[i] + (1 if p[i] < goal[i] else -1),) + p[i + 1:]
                    self.assertIn(p, poses)
                self.assertEqual(p, goal)
                yes += 1
        self.assertTrue(yes > 800 and no > 50, (yes, no))

    def test_few_blocks_outside_the_corners(self):
        """With k blocks that are not corners no shortest play has 4^k (S + 1) steps, S the sum of the tracks."""
        rng, longest = random.Random(7), 0
        for _ in range(150):
            sizes = [rng.randint(2, 4) for _ in range(4)]
            k, total, corners = rng.choice((1, 1, 2)), sum(sizes) - len(sizes), []
            for _ in range(3):
                i, j = rng.sample(range(4), 2)
                corners.append((i, rng.random() < .5, rng.choice((0, sizes[i] - 1)), j, rng.random() < .5,
                                rng.choice((0, sizes[j] - 1))))
            corners = [c for c in corners if (c[2] > 0) == c[1] and (c[5] > 0) == c[4]]
            studs = studs_of(sizes, corners)
            for _ in range(k):
                i, j = sorted(rng.sample(range(4), 2))
                x, y = sorted(rng.choices(range(sizes[i]), k=2)), sorted(rng.choices(range(sizes[j]), k=2))
                studs.setdefault((i, j), set()).update(product(range(x[0], x[1] + 1), range(y[0], y[1] + 1)))
            for piece in pieces(legal_poses(sizes, studs)):
                start = min(piece)
                first = flood(piece, start)
                start = max(first, key=first.get)
                long = max(flood(piece, start).values())
                self.assertLess(long, 4 ** k * (total + 1))
                longest = max(longest, long - total)
        self.assertGreater(longest, 0)

    def test_a_contact_of_three_parts(self):
        """Six settings of three switches, not all alike.  Greedy play works and medians fail, so the
        theorem needs contacts between two bars."""
        ring = set(product((0, 1), repeat=3)) - {(0, 0, 0), (1, 1, 1)}
        self.assertIsNone(trap(ring))
        self.assertNotIn(median((0, 0, 1), (0, 1, 0), (1, 0, 0)), ring)


class MedianGraphs(unittest.TestCase):
    def rebuild(self, graph):
        """The poses and steps of the machine are the vertices and edges of the graph."""
        sides, studs = bars_of(graph)
        name = {tuple(int(v in s) for s in sides): v for v in graph}
        self.assertEqual(len(name), len(graph))
        poses = legal_poses([2] * len(sides), studs)
        self.assertEqual(poses, set(name))
        for p, v in name.items():
            self.assertEqual({name[q] for _, q in steps(p) if q in poses}, graph[v])

    def test_every_small_graph(self):
        """All graphs on up to five vertices: the recipe works exactly for the median graphs."""
        counts = []
        for n in range(1, 6):
            pairs, good = list(combinations(range(n), 2)), 0
            for bits in range(2 ** len(pairs)):
                graph = {v: set() for v in range(n)}
                for k, (x, y) in enumerate(pairs):
                    if bits >> k & 1:
                        graph[x].add(y)
                        graph[y].add(x)
                if is_median(graph):
                    good += 1
                    self.rebuild(graph)
            counts.append(good)
        # trees, then the square, then the square with one more edge
        self.assertEqual(counts, [1, 1, 3, 16 + 3, 125 + 60])

    def test_pieces_of_machines(self):
        """Pieces with long tracks come back as machines with two positions per bar."""
        rng, done = random.Random(8), 0
        for _ in range(2000):
            sizes = [rng.randint(2, 4) for _ in range(3)]
            corners = []
            for _ in range(5):
                i, j = rng.sample(range(3), 2)
                corners.append((i, rng.random() < .5, rng.randrange(sizes[i]), j, rng.random() < .5,
                                rng.randrange(sizes[j])))
            for piece in pieces(legal_poses(sizes, studs_of(sizes, corners))):
                graph = {p: {q for _, q in steps(p) if q in piece} for p in piece}
                if 4 < len(piece) < 20:
                    self.assertTrue(is_median(graph))
                    self.rebuild(graph)
                    done += 1
        self.assertGreater(done, 100)


class ProtectedOr(unittest.TestCase):
    """An OR vertex with ends x, y, z where x and z never both point in needs one hidden bar with three positions.
    An end that points out keeps the hidden bar off one position, so no two middle positions ever meet."""

    def machine(self, edges, ands, ors):
        """ands: (heavy, light, light), ors: (x, y, z), each an edge end (edge, 0 or 1).  Edge bar at 1 points into end 1."""
        sizes, studs = [2] * len(edges), {}

        def ban(i, a, j, b):
            studs.setdefault((i, j), set()).add((a, b)) if i < j else studs.setdefault((j, i), set()).add((b, a))

        for (h, s), (a, t), (b, u) in ands:
            ban(h, 1 - s, a, 1 - t)
            ban(h, 1 - s, b, 1 - u)
        for ends in ors:
            sizes.append(3)
            for place, (e, s) in enumerate(ends):
                ban(e, 1 - s, len(sizes) - 1, place)
        return sizes, studs

    def test_random_graphs(self):
        rng, done = random.Random(6), 0
        for _ in range(3000):
            k = rng.choice((2, 4))
            edges = list(range(3 * k // 2))
            ends = [(e, s) for e in edges for s in (0, 1)]
            rng.shuffle(ends)
            vertices = [ends[3 * v:3 * v + 3] for v in range(k)]
            if any(len({e for e, _ in v}) < 3 for v in vertices):
                continue
            kinds = [rng.random() < .5 for _ in vertices]
            if all(kinds):
                continue

            def fits(c):
                return all((c[v[0][0]] == v[0][1]) or all(c[e] == s for e, s in v[1:]) if a else
                           any(c[e] == s for e, s in v) for v, a in zip(vertices, kinds))

            configs = {c for c in product((0, 1), repeat=len(edges)) if fits(c)}
            if not configs:
                continue

            def piece_of(c):
                found, todo = {c}, [c]
                while todo:
                    d = todo.pop()
                    for e in edges:
                        f = d[:e] + (1 - d[e],) + d[e + 1:]
                        if f in configs and f not in found:
                            found.add(f)
                            todo.append(f)
                return found

            start = rng.choice(sorted(configs))
            piece = piece_of(start)
            ors = []
            for v, a in zip(vertices, kinds):
                if not a:
                    order = [o for o in permutations(v) if not any(
                        c[o[0][0]] == o[0][1] and c[o[2][0]] == o[2][1] for c in piece)]
                    if not order:
                        break
                    ors.append(order[0])
            else:
                if len(piece) < 2:
                    continue
                sizes, studs = self.machine(edges, [v for v, a in zip(vertices, kinds) if a], ors)
                for (i, j), cells in studs.items():
                    for x, y in cells:
                        self.assertTrue(x in (0, sizes[i] - 1) or y in (0, sizes[j] - 1))
                poses = legal_poses(sizes, studs)
                first = next(p for p in sorted(poses) if p[:len(edges)] == start)
                reached = flood(poses, first)
                self.assertEqual({p[:len(edges)] for p in reached}, piece)
                self.assertEqual({p for p in poses if p[:len(edges)] in piece}, set(reached))
                done += 1
        self.assertGreater(done, 30)


if __name__ == "__main__":
    unittest.main()
