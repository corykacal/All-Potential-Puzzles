"""Checks for research/universal/manifold_bars.md.  Poses are listed from the studs and every shape is recomputed from them."""
import random
import sys
import unittest
from itertools import combinations, permutations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import manifold_bars as m


def surface(P):
    """Connected closed surface?  Returns (Euler characteristic, orientable)."""
    S = set(P)
    assert len(m.components(S)) == 1
    assert all(m.sphere_dimension(m.link(S, p)) == 1 for p in S)
    C = m.cubes(S)
    assert len(C) == 3
    squares = {c: k for k, c in enumerate(C[2])}
    sides = {}
    for (p, (i, j)), k in squares.items():
        for e, s in (((p, i), 1), ((m.move(p, i, 1), j), 1), ((m.move(p, j, 1), i), -1), ((p, j), -1)):
            sides.setdefault(e, []).append((k, s))
    assert all(len(x) == 2 for x in sides.values())
    near = [[] for _ in squares]
    for (a, s), (b, t) in sides.values():
        near[a].append((b, -s * t))
        near[b].append((a, -s * t))
    colour = {0: 1}
    todo = [0]
    good = True
    while todo:
        a = todo.pop()
        for b, w in near[a]:
            if b not in colour:
                colour[b] = colour[a] * w
                todo.append(b)
            elif colour[b] != colour[a] * w:
                good = False
    return len(C[0]) - len(C[1]) + len(C[2]), good


class Rings(unittest.TestCase):
    def test_rings_are_surfaces(self):
        for n in range(4, 8):
            P = m.poses(*m.graph_machine(n, m.ring(n)))
            self.assertEqual(len(P), m.pose_count(n, m.ring(n)))
            self.assertEqual(len(P), 2 ** (n - 2) * (4 + 3 * n))
            chi, good = surface(P)
            genus = 1 + (n - 4) * 2 ** (n - 3)
            self.assertEqual((chi, good), (2 - 2 * genus, True))
            for p in (2, m.PRIME):
                self.assertEqual(m.betti(P, p), [1, 2 * genus, 1])
                self.assertEqual(m.hochster(n, m.ring(n), p), [1, 2 * genus, 1])

    def test_octahedron_is_three_torus(self):
        e = m.octahedron()
        P = m.poses(*m.graph_machine(6, e))
        S = set(P)
        self.assertEqual(len(P), 512)
        self.assertEqual(len(m.components(P)), 1)
        self.assertTrue(all(m.sphere_dimension(m.link(S, p)) == 2 for p in P))
        self.assertEqual(m.euler(P), 0)
        self.assertEqual(m.betti(P), [1, 3, 3, 1])
        self.assertEqual(m.betti(P, m.PRIME), [1, 3, 3, 1])
        self.assertEqual(m.hochster(6, e), [1, 3, 3, 1])

    def test_other_graphs_against_the_formula(self):
        rnd = random.Random(4)
        for _ in range(25):
            n = rnd.randint(3, 6)
            e = [x for x in combinations(range(n), 2) if rnd.random() < .6]
            P = m.poses(*m.graph_machine(n, e))
            self.assertEqual(len(P), m.pose_count(n, e))
            self.assertEqual(m.betti(P), m.hochster(n, e))


class Dodecahedron(unittest.TestCase):
    def setUp(self):
        self.e = m.icosahedron()
        self.joined = {frozenset(x) for x in self.e}

    def legal(self, p):
        half = [i for i, x in enumerate(p) if x == 1]
        return all(frozenset(x) in self.joined for x in combinations(half, 2))

    def test_links_and_count(self):
        K = m.cliques(12, self.e)
        self.assertEqual([len(c) for c in K], [1, 12, 30, 20])
        # poses by brute force over halfway sets, all 3^12 positions are covered by reversing bars
        sets = [h for k in range(13) for h in combinations(range(12), k)
                if all(frozenset(x) in self.joined for x in combinations(h, 2))]
        self.assertEqual(sorted(sets), sorted(c for level in K for c in level))
        count = sum(2 ** (12 - len(h)) for h in sets)
        self.assertEqual(count, 69632)
        self.assertEqual(count, m.pose_count(12, self.e))
        rnd = random.Random(1)
        kinds = set()
        for h in sets:
            for _ in range(2):
                p = tuple(1 if i in h else rnd.choice((0, 2)) for i in range(12))
                # only steps of one or two bars matter for a link
                near = {p} | {m.move(p, i, d) for i in range(12) for d in (1, -1) if 0 <= p[i] + d <= 2}
                near |= {m.move(q, j, d) for q in set(near) for j in range(12) for d in (1, -1) if 0 <= q[j] + d <= 2}
                S = {q for q in near if self.legal(q)}
                adj = m.link(S, p)
                self.assertEqual(m.sphere_dimension(adj), 2)
                kinds.add((len(h), len(adj)))
        self.assertEqual(kinds, {(0, 12), (1, 7), (2, 6), (3, 6)})
        # Euler characteristic from the numbers of unit cubes: an open cube of R_K of dimension k
        # holds 2^j binom(k, j) unit cubes of dimension j
        from math import comb
        cells = [sum(len(K[k]) * 2 ** (12 - k) * comb(k, j) * 2 ** j for k in range(j, 4)) for j in range(4)]
        self.assertEqual(cells[0], 69632)
        self.assertEqual(sum((-1) ** j * c for j, c in enumerate(cells)), 0)

    def test_homology(self):
        b = m.hochster(12, self.e)
        self.assertEqual(b, [1, 935, 935, 1])
        # second way: every proper induced piece lies in the sphere, so loops of a piece are the gaps of the rest
        adj = [set() for _ in range(12)]
        for a, c in self.e:
            adj[a].add(c)
            adj[c].add(a)
        gaps = 0
        for J in range(1, 4096):
            rest = {v for v in range(12) if J >> v & 1}
            parts = 0
            while rest:
                parts += 1
                todo = [rest.pop()]
                while todo:
                    new = adj[todo.pop()] & rest
                    rest -= new
                    todo += new
            gaps += parts - 1
        self.assertEqual(gaps, 935)


class FiveBars(unittest.TestCase):
    def test_every_genus(self):
        for g in range(2, 13):
            sizes, studs = m.genus_machine(g)
            self.assertEqual(len(sizes), 5)
            self.assertEqual(sorted(sizes)[:4], [3] * 4)
            self.assertEqual(surface(m.poses(sizes, studs)), (2 - 2 * g, True))
        self.assertEqual(m.betti(m.poses(*m.genus_machine(4)), m.PRIME), [1, 8, 1])

    def test_two_long_bars(self):
        for k, l in ((1, 1), (2, 1), (2, 2), (3, 1)):
            sizes, studs = m.grid_machine(k, l)
            self.assertEqual(surface(m.poses(sizes, studs)), (-8 * k * l, True))

    def test_genus_four(self):
        P = m.poses(*m.GENUS_FOUR)
        self.assertEqual(len(P), 194)
        self.assertEqual(surface(P), (-6, True))

    def test_five_studs(self):
        for g, size in ((2, 126), (3, 140), (5, 152)):
            studs = m.SMALL[g]
            self.assertEqual(sum(map(len, studs.values())), 5)
            P = m.poses([3] * 5, studs)
            self.assertEqual(len(P), size)
            self.assertEqual(surface(P), (2 - 2 * g, True))


class HalfTheBars(unittest.TestCase):
    """The top homology theorem against a direct computation on random rules."""

    def machine(self, rnd, n, top, density):
        sizes = [rnd.randint(3, top) for _ in range(n)]
        studs = {}
        ring_pairs = {tuple(sorted(e)) for e in zip(*[iter(rnd.sample(range(n), n - n % 2))] * 2)}
        for i, j in combinations(range(n), 2):
            bad = {(a, b) for a in range(sizes[i]) for b in range(sizes[j]) if rnd.random() < density}
            if (i, j) in ring_pairs and rnd.random() < .85:
                bad = {(rnd.randint(1, sizes[i] - 2), rnd.randint(1, sizes[j] - 2)) for _ in range(rnd.randint(1, 3))}
            if bad:
                studs[i, j] = bad
        return sizes, studs

    def test_random_rules(self):
        rnd = random.Random(7)
        seen = {}
        for trial in range(300):
            n = (3, 4, 4, 4, 5)[trial % 5]
            sizes, studs = self.machine(rnd, n, 5 if n < 5 else 3, rnd.choice((0, .01, .03, .06, .12)))
            P = m.poses(sizes, studs)
            if not P:
                continue
            b = m.betti(P) + [0] * n
            self.assertTrue(all(x == 0 for x in b[n // 2 + 1:]), (sizes, studs, b))
            if n == 4:
                t = m.independent_tori(sizes, studs)
                self.assertEqual(b[2], t, (sizes, studs))
                seen[t] = seen.get(t, 0) + 1
        self.assertGreater(sum(c for t, c in seen.items() if t), 40)
        self.assertGreater(len(seen), 3)

    def test_six_bars(self):
        rnd = random.Random(11)
        values = set()
        for _ in range(12):
            studs = {}
            for i, j in combinations(range(6), 2):
                if (i // 2 == j // 2) or rnd.random() < .12:
                    studs[i, j] = {(1, 1)} if rnd.random() < .8 else {(rnd.randint(0, 2), rnd.randint(0, 2))}
            P = m.poses([3] * 6, studs)
            b = m.betti(P) + [0] * 6
            t = m.independent_tori([3] * 6, studs)
            self.assertEqual(b[3], t)
            self.assertFalse(any(b[4:]))
            values.add(t)
        self.assertGreater(len(values), 1)


class Plays(unittest.TestCase):
    def lift(self, word, n, joined):
        """Decide shrinking without the rewriting rule: two plays agree when they cross the same walls.
        The matrices of the reflection representation act faithfully."""
        v = [[int(i == j) for j in range(n)] for i in range(n)]
        for a in word:
            for row in v:
                # s_a(e_b) = e_b - 2B(a,b) e_a with B = 1, 0 (joined), -1 (not joined)
                row[a] = -row[a] + sum(2 * row[b] for b in range(n) if b != a and frozenset((a, b)) not in joined)
        return v == [[int(i == j) for j in range(n)] for i in range(n)]

    def test_rewriting_against_matrices(self):
        rnd = random.Random(3)
        both = [0, 0]
        for n, edges in ((5, m.ring(5)), (12, m.icosahedron())):
            joined = {frozenset(x) for x in edges}
            for _ in range(1500):
                w = [rnd.randrange(n) for _ in range(rnd.randint(1, 4))]
                w = w + w[::-1] if rnd.random() < .5 else w * 2
                for _ in range(3 * len(w)):
                    k = rnd.randrange(len(w) - 1)
                    if frozenset(w[k:k + 2]) in joined or rnd.random() < .02:
                        w[k:k + 2] = w[k:k + 2][::-1]
                short = not m.reduce_play(w, joined)
                both[short] += 1
                self.assertEqual(short, self.lift(w, n, joined), w)
        self.assertTrue(min(both) > 300)

    def test_each_bar_twice(self):
        """Each bar flipped exactly twice: shrinkable exactly when no two unjoined bars alternate."""
        joined = {frozenset(x) for x in m.ring(5)}
        rnd = random.Random(5)
        for _ in range(3000):
            w = [0, 1, 2, 3, 4] * 2
            rnd.shuffle(w)
            alternate = any([x for x in w if x in (a, b)][:2] != [x for x in w if x in (a, b)][2:][::-1]
                            and [x for x in w if x in (a, b)][0] != [x for x in w if x in (a, b)][1]
                            for a, b in combinations(range(5), 2) if frozenset((a, b)) not in joined)
            self.assertEqual(not m.reduce_play(w, joined), not alternate)

    def test_printed_plays(self):
        joined = {frozenset((i + 1, (i + 1) % 5 + 1)) for i in range(5)}
        self.assertEqual(m.reduce_play([1, 5, 2, 1, 3, 2, 4, 3, 5, 4], joined), [])
        self.assertEqual(len(m.reduce_play([1, 5, 2, 3, 1, 2, 4, 3, 5, 4], joined)), 6)
        self.assertEqual(m.reduce_play([1, 3, 1, 3], joined), [1, 3, 1, 3])
        faces = {x: k for k, x in enumerate('T 1 2 3 4 5 6 7 8 9 10 B'.split())}
        touch = {frozenset(x) for x in m.icosahedron()}
        play = [faces[x] for x in '10 9 5 10 4 9 5 3 8 4 2 T 3 1 2 T 6 1 7 B 6 8 7 B'.split()]
        twin = [faces[x] for x in '10 9 5 10 4 9 5 3 8 4 2 T 1 3 2 T 6 1 7 B 6 8 7 B'.split()]
        for w in (play, twin):
            self.assertEqual(sorted(w), sorted(2 * list(range(12))))
        self.assertEqual(m.reduce_play(play, touch), [])
        self.assertTrue(m.reduce_play(twin, touch))
        self.assertTrue(self.lift(play, 12, touch))
        self.assertFalse(self.lift(twin, 12, touch))


if __name__ == '__main__':
    unittest.main()
