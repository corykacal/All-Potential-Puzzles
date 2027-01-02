"""Checks of research/bars/median_bars.md. Everything is rebuilt by listing all poses."""
from itertools import combinations, permutations, product
import random
import unittest

if __package__:
    from . import median_bars as mb
else:
    import median_bars as mb


def random_tree(n, r):
    return mb.graph([(i, r.randrange(i)) for i in range(1, n)], n)


def hull(d, S):
    """The least convex set of vertices that holds S."""
    while True:
        T = S | {w for u in S for v in S for w in range(len(d)) if d[u][w]+d[w][v] == d[u][v]}
        if T == S:
            return S
        S = T


def expand(adj, C):
    """A second copy of the convex set C, joined to the first. Mulder: this gives all median graphs."""
    C = sorted(C)
    new = {c: len(adj)+i for i, c in enumerate(C)}
    out = [set(a) for a in adj]+[set() for _ in C]
    for c in C:
        out[c].add(new[c])
        out[new[c]] |= {c} | {new[e] for e in C if e in adj[c]}
    return out


def random_median(n, r):
    adj = [set()]
    while len(adj) < n:
        C = hull(mb.distances(adj), {r.randrange(len(adj)) for _ in range(r.choice((1, 1, 1, 2, 2, 3)))})
        adj = expand(adj, C)
    return adj


def grid(*sizes):
    P = list(product(*map(range, sizes)))
    at = {p: i for i, p in enumerate(P)}
    return mb.graph([(at[p], at[q]) for p in P for i in range(len(p))
                     for q in [p[:i]+(p[i]+1,)+p[i+1:]] if q in at], len(P))


def classes(n):
    """All simple graphs on n vertices up to renaming, each with the smallest code of its class."""
    E = list(combinations(range(n), 2))
    at = {e: i for i, e in enumerate(E)}
    moves = [[at[min(p[a], p[b]), max(p[a], p[b])] for a, b in E] for p in permutations(range(n))]
    seen, out = set(), {}
    for m in range(1 << len(E)):
        if m not in seen:
            bits = [i for i in range(len(E)) if m >> i & 1]
            orbit = {sum(1 << p[i] for i in bits) for p in moves}
            seen |= orbit
            out[m] = [E[i] for i in bits]
    return out


def code(adj):
    n = len(adj)
    E = list(combinations(range(n), 2))
    return min(sum(1 << i for i, (a, b) in enumerate(E) if p[b] in adj[p[a]]) for p in permutations(range(n)))


def free_pairs(n, pairs):
    """Two-place bars, no two of a pair both on. Returns the graph of poses, its halves and the bars."""
    P = mb.poses([1]*n, [(i, '>', 1, k, '>', 1) for i, k in pairs])
    at = {p: v for v, p in enumerate(P)}
    adj = [{at[q] for q in mb.steps(p, at)} for p in P]
    H = mb.halves(adj)
    return adj, H, [[h if not H[h] & 1 else h ^ 1] for h in range(0, len(H), 2)]


def one_schedule(wanted, must):
    """True if one relay settles all wanted pairs of halves. `must` holds the pairs that touch."""
    names = sorted({h for p in wanted for h in p})

    def go(line, left):
        if not left:
            return True
        for g in left:
            behind, ok = False, True
            for h in line:                       # from right to left, g is the next left end
                behind = behind or (g, h) in must
                if behind and frozenset((g, h)) in wanted:
                    ok = False
                    break
            if ok and go(line+[g], [h for h in left if h != g]):
                return True
        return False
    return go([], names)


class Recognize(unittest.TestCase):
    def test_reasons_can_be_checked(self):
        ring = lambda n: mb.graph([(i, (i+1) % n) for i in range(n)])
        cube = [e for e in ((a, a ^ 1 << i) for a in range(7) for i in range(3)) if max(e) < 7]
        cases = [ring(3), ring(5), ring(6), ring(8), mb.graph([(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]),
                 mb.graph(cube), mb.graph([(0, 1), (2, 3)])]
        for adj in cases:
            why = mb.not_median(adj)
            d = mb.distances(adj)
            if why[0] == 'apart':
                self.assertEqual(d[why[1]][why[2]], -1)
                continue
            x, y, z, m = why[1:]
            there = [w for w in range(len(adj)) if all(d[a][w]+d[w][b] == d[a][b]
                                                       for a, b in ((x, y), (y, z), (x, z)))]
            self.assertEqual(there, m)
            self.assertNotEqual(len(m), 1)

    def test_small_median_graphs_against_expansions(self):
        level, known = {1: {0: [set()]}}, {1: {0}}
        for n in range(2, 7):
            level[n] = {}
            for k in range(1, n):
                for adj in level[k].values():
                    d = mb.distances(adj)
                    for S in range(1, 1 << k):
                        C = {v for v in range(k) if S >> v & 1}
                        if len(C) == n-k and hull(d, C) == C:
                            new = expand(adj, C)
                            level[n].setdefault(code(new), new)
            known = {m for m, E in classes(n).items() if mb.not_median(mb.graph(E, n)) is None}
            self.assertEqual({min(k for k in [m]) for m in known}, set(level[n]))


class Build(unittest.TestCase):
    def check(self, adj):
        H, bars, contacts = mb.compile_graph(adj)
        self.assertTrue(mb.gives_back(adj, H, bars, contacts))
        for c in contacts:
            self.assertFalse(mb.gives_back(adj, H, bars, [x for x in contacts if x != c]))
        return H, bars, contacts

    def test_matching(self):
        r = random.Random(1)
        for _ in range(300):
            n = r.randrange(2, 9)
            E = [e for e in combinations(range(n), 2) if r.random() < r.choice((.2, .4, .7))]
            adj = [[b if a == v else a for a, b in E if v in (a, b)] for v in range(n)]
            mate = mb.matching(n, adj)
            size = sum(m >= 0 for m in mate)//2
            self.assertTrue(all(m < 0 or mate[m] == v and m in adj[v] for v, m in enumerate(mate)))

            def best(E):
                return max((1+best([f for f in E[i+1:] if not set(f) & set(e)]) for i, e in enumerate(E)), default=0)
            self.assertEqual(size, best(E))

    def test_trees(self):
        r = random.Random(2)
        for _ in range(150):
            adj = random_tree(r.randrange(2, 14), r)
            H, bars, _ = self.check(adj)
            self.assertEqual(len(bars), (sum(len(a) == 1 for a in adj)+1)//2)
            flat = mb.crossing_bars(H, 2)
            self.assertEqual(flat is not None, max(map(len, adj)) <= 4)
            three = mb.crossing_bars(H, 3, 99)
            self.assertEqual(three is not None, max(map(len, adj)) <= 6)

    def test_grids_and_cubes(self):
        for sizes in ((2,), (7,), (3, 4), (2, 2, 2), (2, 3, 4), (2, 2, 2, 2), (3, 3, 3)):
            H, bars, contacts = self.check(grid(*sizes))
            self.assertEqual((sorted(map(len, bars)), contacts), (sorted(s-1 for s in sizes), []))

    def test_random_median_graphs(self):
        r = random.Random(3)
        for _ in range(150):
            adj = random_median(r.randrange(4, 30), r)
            self.assertIsNone(mb.not_median(adj))
            H, _, _ = self.check(adj)
            flat = mb.crossing_bars(H, 2, 99) if len(H) <= 30 else None
            if flat:
                bars, side = flat
                contacts = mb.contact_list(H, bars)
                self.assertTrue(all(side[c[0]] != side[c[3]] for c in contacts))
                self.assertTrue(mb.gives_back(adj, H, bars, contacts))

    def test_fewest_bars_by_trying_all_chains(self):
        r = random.Random(4)
        for _ in range(60):
            adj = random_median(r.randrange(4, 14), r)
            H = mb.halves(adj)
            m = len(H)//2
            if m > 7:
                continue
            nested = lambda e, f: any(mb.inside(H[2*e+a], H[2*f+b]) for a in (0, 1) for b in (0, 1))

            def chain(S):
                # a bar is a set of walls with sides that can be put in one nested row
                for o in product((0, 1), repeat=len(S)):
                    P = sorted((H[2*w+a] for w, a in zip(S, o)), key=lambda x: bin(x).count('1'))
                    if all(mb.inside(a, b) for a, b in zip(P, P[1:])):
                        return True
                return False

            def parts(left):
                if not left:
                    return 0
                a, rest = left[0], left[1:]
                return min(1+parts([x for x in rest if x not in S]) for k in range(len(rest)+1)
                           for S in combinations(rest, k) if chain((a,)+S))
            self.assertEqual(len(mb.fewest_bars(H)), parts(list(range(m))))

    def test_smallest_tree_with_an_extra_bar(self):
        adj = mb.graph([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9)])
        H = mb.halves(adj)
        self.assertEqual((len(mb.fewest_bars(H)), len(mb.crossing_bars(H, 2)[0])), (3, 4))


class Relays(unittest.TestCase):
    def test_all_contact_graphs_up_to_five_bars(self):
        count = {}
        for n in range(2, 6):
            for E in classes(n).values():
                adj, H, bars = free_pairs(n, E)
                number, side, plan = mb.fewest_relays(H, bars)
                count[n, number] = count.get((n, number), 0)+1
                tops, contacts = mb.with_relays(H, bars, side, plan)
                self.assertTrue(mb.exact(adj, H, bars, tops, contacts))
                across = list(side)+[1-s for s, _ in plan]
                self.assertTrue(all(across[c[0]] != across[c[3]] for c in contacts))
                self.assertEqual(number == 0, mb.two_sides(n, E) is not None)
        self.assertEqual(count, {(2, 0): 2, (3, 0): 3, (3, 1): 1, (4, 0): 7, (4, 1): 4, (5, 0): 13, (5, 1): 21})

    def test_two_triples_need_two(self):
        adj, H, bars = free_pairs(6, [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)])
        number, side, plan = mb.fewest_relays(H, bars)
        self.assertEqual(number, 2)
        self.assertTrue(mb.exact(adj, H, bars, *mb.with_relays(H, bars, side, plan)))

    def test_stars(self):
        for tips, want in ((3, 0), (4, 0), (5, 1), (6, 1), (7, 1), (8, 1)):
            adj = mb.graph([(0, i+1) for i in range(tips)])
            H, bars, _ = mb.compile_graph(adj)
            number, side, plan = mb.fewest_relays(H, bars)
            self.assertEqual(number, want)
            self.assertTrue(mb.exact(adj, H, bars, *mb.with_relays(H, bars, side, plan)))

    def test_two_relays_for_every_tree(self):
        r = random.Random(5)
        for _ in range(60):
            adj = random_tree(r.randrange(2, 11), r)
            H, bars, side, plan = mb.tree_machine(adj)
            self.assertLessEqual(len(plan), 2)
            tops, contacts = mb.with_relays(H, bars, side, plan)
            across = list(side)+[1-s for s, _ in plan]
            self.assertTrue(all(across[c[0]] != across[c[3]] for c in contacts))
            self.assertTrue(mb.exact(adj, H, bars, tops, contacts))
            self.assertTrue(all(t <= len(adj) for t in tops[len(bars):]))

    def test_tree_with_26_vertices(self):
        """Random ways to lay its edges. One relay never settles all contacts of the crowded direction."""
        r = random.Random(6)
        edges = [(0, c) for c in range(1, 6)]+[(c, 4*c+2+k) for c in range(1, 6) for k in range(4)]
        adj = mb.graph(edges)
        self.assertEqual(len(adj), 26)
        H = mb.halves(adj)
        need = mb.covers(H)
        for _ in range(150):
            # at every vertex at most two edges run in direction 1, all others in direction 0
            load, up = [0]*26, set()
            for w in r.sample(range(25), 25):
                ends = [v for v in range(26) if any((H[2*w] >> v & 1) != (H[2*w] >> u & 1) for u in adj[v])]
                if all(load[v] < 2 for v in ends):
                    up.add(w)
                    for v in ends:
                        load[v] += 1
            inside = [p for p in need if p[0]//2 not in up and p[1]//2 not in up]
            taken, wanted = set(), set()
            for g, h in r.sample(inside, len(inside)):       # some pairs share a bar and need no contact
                if g not in taken and h not in taken:
                    taken |= {g, h}
                else:
                    wanted.add(frozenset((g, h)))
            names = {h for p in wanted for h in p}
            must = {(g, h) for g in names for h in names if g//2 == h//2 or H[g] & H[h]}
            # three outward contacts at three children are enough to refute one relay
            core = set()
            for c in range(1, 6):
                away = next(h for h in range(50) if H[h] >> 0 & 1 and not H[h] >> c & 1
                            and all(not H[h] >> v & 1 for v in range(4*c+2, 4*c+6)))
                for p in wanted:
                    if away ^ 1 not in p and away in p:
                        other = next(h for h in p if h != away)
                        if bin(H[other]).count('1') == 1:
                            core.add(p)
                            break
            if len(core) >= 3:
                self.assertFalse(one_schedule(set(list(core)[:3]), must))
            self.assertGreaterEqual(len(core), 3)


class Layout(unittest.TestCase):
    def test_demo(self):
        parts = mb.layout(mb.DEMO_TOPS, mb.DEMO, mb.DEMO_SIDE)
        self.assertEqual(mb.check_layout(mb.DEMO_TOPS, mb.DEMO, mb.DEMO_SIDE, parts),
                         {'free': 25, 'closed': 50, 'strange': 20, 'apart': 50})
        text = mb.demo()
        self.assertIn("36 poses, 66 steps. Median graph: yes. Fewest bars for this graph: 4.", text)
        self.assertIn("12 steps, the farthest pair of poses: yes", text)

    def test_random_boards(self):
        r = random.Random(7)
        for _ in range(200):
            low, high = r.randrange(1, 4), r.randrange(1, 4)
            tops = [r.randrange(1, 5) for _ in range(low+high)]
            side = [0]*low+[1]*high
            contacts = [(i, r.choice('<>'), r.randint(1, tops[i]), k, r.choice('<>'), r.randint(1, tops[k]))
                        for i in range(low) for k in range(low, low+high) for _ in range(r.randrange(3))]
            if not contacts:
                continue
            parts = mb.layout(tops, contacts, side)
            try:
                got = mb.check_layout(tops, contacts, side, parts)
            except ValueError:                       # every place of a crossing is closed
                continue
            self.assertGreaterEqual(got['free'], 25)
            self.assertGreaterEqual(got['closed'], 50)
            self.assertTrue(got['strange'] is None or got['strange'] >= 20)

    def test_loose_bars_round_to_legal_poses(self):
        """Bars anywhere between places, pins off by the largest drift. If no pin is in a block, the nearest
        places are legal."""
        r = random.Random(8)
        tops, side = mb.DEMO_TOPS, mb.DEMO_SIDE
        parts = mb.layout(tops, mb.DEMO, side)
        dx, dy = mb.drift(tops, parts, side)
        self.assertLess(max(dx, dy), 25)
        legal, seen = set(mb.poses(tops, mb.DEMO)), 0
        for _ in range(40000):
            at = [r.uniform(0, 3) for _ in range(4)]
            ok = True
            for i, k, b in parts['blocks']:
                pin = parts['pins'][i, k]
                here = mb.shift(pin, -100*at[i]+r.uniform(-dx, dx), 100*at[k]+r.uniform(-dy, dy))
                ok = ok and mb.room(here, b) >= 0
            if ok:
                seen += 1
                self.assertIn(tuple(round(x) for x in at), legal)
        self.assertGreater(seen, 1000)


if __name__ == '__main__':
    unittest.main()
