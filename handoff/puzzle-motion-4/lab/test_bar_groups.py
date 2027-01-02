"""Checks of research/universal/bar_groups.md.  python -B lab/test_bar_groups.py"""
import itertools
import os
import random
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bar_groups as bg


def cosets(q, s):
    """Cosets of the subgroup of s, as sets of elements, without using the retractions."""
    sub, todo = {q.one}, [q.one]
    while todo:
        a = todo.pop()
        for v in s:
            b = q.mul(a, q.gen(v))
            if b not in sub:
                sub.add(b)
                todo.append(b)
    left, out = set(q.elements()), []
    while left:
        c = frozenset(q.mul(min(left), h) for h in sub)
        out.append(c)
        left -= c
    return out


class Cosets(unittest.TestCase):
    def test_group_and_retractions(self):
        q = bg.Quotient('abc', ('ab',), 3)
        rng = random.Random(5)
        every = list(q.elements())
        for _ in range(300):
            a, b, c = (rng.choice(every) for _ in range(3))
            self.assertEqual(q.mul(q.mul(a, b), c), q.mul(a, q.mul(b, c)))
            self.assertEqual(q.mul(a, q.inv(a)), q.one)
            for s in ('', 'a', 'bc', 'ac'):
                self.assertEqual(q.keep(s, q.mul(a, b)), q.mul(q.keep(s, a), q.keep(s, b)))
        ab = q.mul(q.gen('a'), q.gen('b')), q.mul(q.gen('b'), q.gen('a'))
        ac = q.mul(q.gen('a'), q.gen('c')), q.mul(q.gen('c'), q.gen('a'))
        self.assertEqual(ab[0], ab[1])
        self.assertNotEqual(ac[0], ac[1])

    def test_meeting_rule(self):
        """The rule by two projections agrees with real intersections of cosets."""
        for letters, joined, m in (('abc', ('ab',), 2), ('abc', ('ab', 'bc'), 3)):
            q = bg.Quotient(letters, joined, m)
            subsets = [''.join(s) for k in range(len(letters) + 1) for s in itertools.combinations(letters, k)]
            table = {s: cosets(q, s) for s in subsets}
            rng = random.Random(3)
            for _ in range(600):
                s, t = rng.choice(subsets), rng.choice(subsets)
                c, d = rng.choice(table[s]), rng.choice(table[t])
                self.assertEqual(q.meet(s, q.coset(s, min(c)), t, q.coset(t, min(d))), bool(c & d))


class Covers(unittest.TestCase):
    def test_all_small_graphs(self):
        """Every pose allowed by the pair rules is one cube of the cover, and steps are faces."""
        cases = [(n, 2) for n in (1, 2, 3)] + [(1, 3), (2, 3)]
        for n, m in cases:
            letters = 'abc'[:n]
            pairs = [''.join(p) for p in itertools.combinations(letters, 2)]
            for k in range(len(pairs) + 1):
                for joined in itertools.combinations(pairs, k):
                    self.check(bg.Quotient(letters, joined, m))

    def test_four_letters(self):
        self.check(bg.Quotient('abcd', ('ab', 'bc', 'cd', 'da'), 2))
        self.check(bg.Quotient('abcd', ('ab', 'bc', 'cd'), 2))

    def check(self, q):
        cover = bg.Cover(q)
        machine = cover.machine()
        poses = list(machine.poses())
        cliques = list(cover.cliques())
        cubes = {(a, s): cover.pose(a, s) for a in q.elements() for s in cliques}
        self.assertEqual(len(set(cubes.values())), len(cubes))
        self.assertEqual(set(poses), set(cubes.values()))
        self.assertEqual(len(poses), len(set(poses)))
        faces = set()
        for (a, s), p in cubes.items():
            for v in s:
                rest = tuple(u for u in s if u != v)
                faces |= {(p, cubes[a, rest]), (p, cubes[q.mul(a, q.gen(v)), rest])}
        steps = {(p, r) for p in poses for _, r in machine.steps(p)}
        self.assertEqual(steps, faces | {(b, a) for a, b in faces})


class Pieces(unittest.TestCase):
    def test_torus_with_a_hole(self):
        x = bg.HOLED_TORUS
        self.assertTrue(x.local_isometry())
        r = x.realize(2)
        self.assertTrue(r['embedded'] and r['clean'] and r['piece'])
        self.assertEqual((r['parts'], r['sheets'], r['cubes'], r['reachable']), (4, 32, 480, 480))

    def test_graph(self):
        theta = bg.Labelled([(0, v, 1) for v in 'abc'], ())
        r = theta.realize(2)
        self.assertTrue(r['embedded'] and r['clean'] and r['piece'])

    def test_twisted_product(self):
        """Two corners, eight edges, eight squares. A shallow cover is not embedded, a good one is a machine."""
        x = bg.TWISTED
        self.assertTrue(x.local_isometry())
        self.assertFalse(x.realize(3)['embedded'])
        self.assertTrue(x.realize(2)['piece'])

    def test_random_complexes(self):
        """Random connected parts of finite covers, closed up under squares. Whenever the two properties
        of the proof of Theorem 3 hold for m = 2, the piece is the cover. Sometimes m = 2 is not enough."""
        rng, done, shallow = random.Random(4), 0, 0
        while done < 60:
            letters = 'abc'[:rng.choice((2, 3, 3))]
            joined = [u + v for u, v in itertools.combinations(letters, 2) if rng.random() < .6]
            q = bg.Quotient(letters, joined, rng.choice((2, 3)))
            x = random_part(q, letters, rng.choice((3, 5, 8, 12)), rng)
            self.assertTrue(x.local_isometry())
            r = x.realize(2)
            if r['embedded'] and r['clean']:
                self.assertTrue(r['piece'])
                done += 1
            else:
                shallow += 1
        self.assertGreater(shallow, 5)


def random_part(q, letters, tries, rng):
    """A connected set of edges of the cover for q that contains every square two of whose edges
    with a common corner it contains."""
    corners, edges = {q.one}, set()

    def end(x, v, s):
        return q.mul(x, q.gen(v, s))

    def edge(x, v, s):
        return (x, v) if s > 0 else (end(x, v, s), v)

    def add(x, v, s):
        new = edge(x, v, s) not in edges
        edges.add(edge(x, v, s))
        corners.update((x, end(x, v, s)))
        return new
    for _ in range(tries):
        add(rng.choice(sorted(corners)), rng.choice(letters), rng.choice((1, -1)))
    grown = True
    while grown:
        grown = False
        for x in list(corners):
            out = [(v, s) for v in letters for s in (1, -1) if edge(x, v, s) in edges]
            for (u, a), (v, b) in itertools.combinations(out, 2):
                if u != v and frozenset((u, v)) in q.joined:
                    grown |= add(end(x, u, a), v, b) | add(end(x, v, b), u, a)
    return bg.Labelled([(x, v, end(x, v, 1)) for x, v in edges], [''.join(sorted(p)) for p in q.joined])


class Squares(unittest.TestCase):
    def shuffled(self, squares, seed):
        """Forget all names: number the corners at random, turn and mirror the squares."""
        rng = random.Random(seed)
        corners = sorted({v for q in squares for v in q})
        name = dict(zip(corners, rng.sample(range(len(corners)), len(corners))))
        out = [tuple(name[v] for v in (q if rng.random() < .5 else q[::-1])) for q in squares]
        rng.shuffle(out)
        return bg.Complex(out)

    def test_surfaces_from_plain_squares(self):
        for rows, chi, oriented, counts in ((bg.GENUS_TWO, -2, True, (14, 32, 16)), (bg.SIX_CROSSCAPS, -4, False, (16, 40, 20))):
            cx = self.shuffled(bg.product_squares(rows), 7)
            self.assertEqual((len(cx.corners), len(cx.edges), len(cx.squares)), counts)
            self.assertEqual(cx.surface(), (chi, oriented, True))
            self.assertEqual(cx.faults(), set())
            r = bg.report(cx)
            self.assertEqual(r['parts'], 2)
            self.assertTrue(r['exact'] and r['piece'])
            self.assertEqual(r['poses'], sum(counts))
            # One part for each wall loses too much.
            self.assertFalse(bg.report(cx, [frozenset([w]) for w in cx.walls])['piece'])

    def test_five_bars_as_three_parts(self):
        """The surface of genus two made by five bars and five studs, from its 128 squares alone."""
        cx = bg.Complex(*bg.bars_to_squares(*bg.FIVE_BARS))
        self.assertEqual(cx.surface(), (-2, True, True))
        small = frozenset((0, 4))
        first = frozenset((1, 2, 8, 11, 12, 13, 14, 17, 19, 20, 22, 23))
        r = bg.report(cx, [small, first, frozenset(cx.walls) - small - first])
        self.assertTrue(r['exact'])
        self.assertEqual((r['parts'], r['poses']), (3, 126 + 256 + 128))

    def test_faults(self):
        strip = [(0, 1, 11, 10), (1, 2, 12, 11), (2, 10, 0, 12)]
        self.assertIn('a wall has one side', bg.Complex(strip).faults())
        self.assertEqual(bg.Complex([(0, 1, 2, 3)]).faults(), set())


class Factors(unittest.TestCase):
    """Lemma 5 on random straight bars: if a closed play has independent factors, each factor is closed."""

    def test_factors_of_closed_plays(self):
        rng, split, seen = random.Random(11), 0, 0
        for _ in range(60):
            sizes = [3, 3, 3, 3]
            pairs = list(itertools.combinations(range(4), 2))
            bad = {(0, 1): {(1, 1)}, (2, 3): {(1, 1)}}
            for e in pairs:
                for _ in range(rng.choice((0, 0, 0, 1))):
                    bad.setdefault(e, set()).add((rng.randrange(3), rng.randrange(3)))
            legal = [p for p in itertools.product(*map(range, sizes))
                     if all((p[i], p[j]) not in bad.get((i, j), ()) for i, j in pairs)]
            if not legal:
                continue
            ok = set(legal)

            def joined(u, v):
                (i, a), (j, b) = sorted((u, v))
                return i != j and all((x, y) not in bad.get((i, j), ()) for x in (a, a + 1) for y in (b, b + 1))

            def walk(p, word):
                for (i, a), s in word:
                    p = p[:i] + (a + (s > 0),) + p[i + 1:] if p[i] == a + (s < 0) else None
                    if p is None or p not in ok:
                        return None
                return p
            for _ in range(40):
                p = q = rng.choice(legal)
                word = []
                for _ in range(rng.choice((40, 80, 120, 200))):
                    i, s = rng.randrange(4), rng.choice((1, -1))
                    r = q[:i] + (q[i] + s,) + q[i + 1:]
                    if r in ok:
                        word.append(((i, min(q[i], r[i])), s))
                        q = r
                back = self.path(ok, q, p)
                if back is None:
                    continue
                word = self.shorten(word + back, joined)
                self.assertEqual(walk(p, word), p)
                front = []
                while True:                      # move first letters that cancel at the end into the conjugator
                    k = self.end_pair(word, joined)
                    if k is None:
                        break
                    front.append(word[k[0]])
                    word = [x for n, x in enumerate(word) if n not in k]
                start = walk(p, front)
                self.assertIsNotNone(start)
                self.assertEqual(walk(start, word), start)
                letters = {v for v, _ in word}
                groups = []
                while letters:
                    g, todo = set(), [letters.pop()]
                    while todo:
                        v = todo.pop()
                        g.add(v)
                        near = {u for u in letters if not joined(u, v)}
                        letters -= near
                        todo += near
                    groups.append(g)
                seen += bool(word)
                split += len(groups) > 1
                for g in groups:
                    self.assertEqual(walk(start, [x for x in word if x[0] in g]), start)
        self.assertGreater(seen, 200)
        self.assertGreater(split, 50)

    @staticmethod
    def path(ok, q, p):
        from collections import deque
        come, todo = {q: None}, deque([q])
        while todo:
            a = todo.popleft()
            if a == p:
                out = []
                while come[a]:
                    a, step = come[a]
                    out.append(step)
                return out[::-1]
            for i in range(len(a)):
                for s in (1, -1):
                    b = a[:i] + (a[i] + s,) + a[i + 1:]
                    if b in ok and b not in come:
                        come[b] = a, ((i, min(a[i], b[i])), s)
                        todo.append(b)

    @staticmethod
    def shorten(word, joined):
        row = []
        for v, s in word:
            for k in range(len(row) - 1, -1, -1):
                if row[k][0] == v:
                    if row[k][1] == -s:
                        del row[k]
                    else:
                        row.append((v, s))
                    break
                if not joined(row[k][0], v):
                    row.append((v, s))
                    break
            else:
                row.append((v, s))
        return row

    @staticmethod
    def end_pair(word, joined):
        for k, (v, s) in enumerate(word):
            if all(u != v and joined(u, v) for u, _ in word[:k]):
                for n in range(len(word) - 1, k, -1):
                    if word[n] == (v, -s):
                        return k, n
                    if word[n][0] == v or not joined(word[n][0], v):
                        break
        return None


if __name__ == '__main__':
    unittest.main()
