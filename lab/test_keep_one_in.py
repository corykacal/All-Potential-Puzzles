"""Checks of research/bars/keep_one_in.md.

The complete board is cut into stations and corridors, and its shape is compared through ranks over GF(2). The chain is
played with the three conditions of the note. A gate of hidden bars is tested from its table alone. For every set Y of
bars that are in, the hidden poses that need only bars of Y must form one piece, and with Y empty there must be none.
Small gates are also played with their inputs as bars.
"""
from collections import Counter
from itertools import combinations, product
import unittest

if __package__:
    from . import weave_board as wb
    from .test_weave_board import cubes, far, graphs, parts
else:
    import weave_board as wb
    from test_weave_board import cubes, far, graphs, parts


def steps(p):
    return [p[:i]+(a+e,)+p[i+1:] for i, a in enumerate(p) for e in (-1, 1)]


def hidden(tracks, clash, labels=None):
    rows = [()]
    for h, track in enumerate(tracks):
        rows = [p+(a,) for p in rows for a, i in enumerate(track) if (labels is None or i is None or i in labels)
                and all((p[g], a) not in clash.get((g, h), ()) for g in range(h))]
    return rows


def needs(tracks, p):
    return frozenset(t[a] for t, a in zip(tracks, p))-{None}


def pieces(cells):
    return len(parts(cells, steps))


def triangle_free(n, edges):
    joined = {frozenset(e) for e in edges}
    return not any(all(frozenset(p) in joined for p in combinations(t, 2)) for t in combinations(range(n), 3))


def labelled(n):
    pairs = list(combinations(range(n), 2))
    return [[e for i, e in enumerate(pairs) if bits >> i & 1] for bits in range(1 << len(pairs))]


class Gates(unittest.TestCase):
    def play(self, m, n):
        """The three conditions with the inputs as bars of the machine."""
        seen = {}
        for p in wb.poses(m):
            seen.setdefault(m.sign(p), set()).add(p)
        self.assertEqual(set(seen), {y for y in product((0, 1), repeat=n) if any(y)})
        for y, part in seen.items():
            self.assertEqual(pieces(part), 1)
            doors = {m.sign(q) for p in part for q in steps(p) if all(0 <= a < s for a, s in zip(q, m.size)) and wb.legal(m, q)}
            self.assertEqual(doors-{y}, {z for z in seen if sum(a != b for a, b in zip(y, z)) == 1})
        return seen

    def test_bars_alone(self):
        """The chain. No hidden part, at most four places, 4n-4 places and 2n-3 contacts."""
        for n in range(2, 8):
            m = wb.chain(n)
            self.assertEqual((len(m.size), sum(m.size), max(m.size)), (n, 4*n-4, min(n, 4)))
            self.assertEqual(sum(map(len, m.no.values())), 2*n-3)
            self.play(m, n)

    def exact(self, gate, every=True):
        """With every=False only one or two inputs are in. Then each pose that needs more must be able to drop a need."""
        n, tracks, clash = gate
        poses = {p: needs(tracks, p) for p in hidden(tracks, clash)}
        self.assertTrue(all(poses.values()))
        for y in (set(c) for k in (range(1, n+1) if every else (1, 2)) for c in combinations(range(n), k)):
            self.assertEqual(pieces([p for p, w in poses.items() if w <= y] if every else hidden(tracks, clash, y)), 1)
        for p, w in poses.items() if not every else ():
            seen, todo, free = {p}, [p], len(w) < 3
            while todo and not free:
                for q in steps(todo.pop()):
                    if q in poses and poses[q] <= w and q not in seen:
                        free |= poses[q] != w
                        seen.add(q)
                        todo.append(q)
            self.assertTrue(free)

    def test_least_number_of_hidden_bars(self):
        """ceil(2n/3) hidden bars work. All sets of inputs up to n = 9, then one or two in and a descent."""
        for n in range(3, 12):
            gate = wb.press(n)
            self.assertEqual((gate.n, len(gate.tracks)), (n, -(-2*n//3)))
            self.assertLessEqual(max(map(len, gate.tracks)), 6)
            self.exact(gate, n < 10)

    def test_with_inputs(self):
        for n in range(3, 7):
            self.play(wb.attach(wb.press(n)), n)

    def test_six_switches(self):
        """Two teams of hidden bars, written out by hand. From only switch 1 to only switch 4 there is one shortest play."""
        tracks = [(4, None, None, 0), (5, None, None, 1), (4, None, None, 2), (5, None, None, 3)]
        clash = {(0, 1): {(2, 2)}, (2, 3): {(2, 2)}, **{(g, h): {(1, 1)} for g in (0, 1) for h in (2, 3)}}
        self.assertEqual(wb.press(6), (6, tracks, clash))
        self.assertEqual(len(hidden(tracks, clash)), 176)
        m = wb.attach(wb.press(6))
        poses, start = set(wb.poses(m)), (1, 0, 0, 0, 0, 0, 3, 2, 1, 2)
        cost, ways, now = {start: 0}, Counter({start: 1}), [start]
        while not any(p[:6] == (0, 0, 0, 1, 0, 0) for p in now):
            later = Counter()
            for p in now:
                for q in steps(p):
                    if q in poses and q not in cost:
                        later[q] += ways[p]
            cost.update(dict.fromkeys(later, cost[now[0]]+1))
            ways, now = later, list(later)
        self.assertEqual([(cost[p], ways[p]) for p in now if p[:6] == (0, 0, 0, 1, 0, 0)], [(6, 1)])

    def test_one_hidden_bar_is_not_enough(self):
        """Three inputs and one hidden bar with up to five places and any needs on every place."""
        sets = [frozenset(c) for k in range(1, 4) for c in combinations(range(3), k)]
        for size in range(1, 6):
            for track in product(sets, repeat=size):            # a place without needs would allow all three out
                self.assertFalse(all(pieces([(a,) for a, w in enumerate(track) if w <= y]) == 1 for y in sets))


class CompleteBoard(unittest.TestCase):
    def space(self, n, edges):
        m = wb.arrow_board(n, edges)
        self.assertEqual((len(m.size), max(m.size)), (2*n, min(n, 4)))
        poses = set(wb.poses(m))
        return m, poses, {p: m.sign(p) for p in poses}

    def test_three_towns(self):
        """The example of the note from its rules in words. Fourteen moves, and no way around town 2."""
        strips = ['RN', 'LRN', 'SLN']*2

        def rows(p):
            word = ''.join(s[a] for s, a in zip(strips, p))
            return word[:3], word[3:]

        def legal(p):
            one = all(a[0]+b[2] != 'NN' for a in rows(p) for b in rows(p))
            return one and all('RL' not in r and r[0]+r[2] != 'RS' for r in rows(p))
        poses = {p for p in product(*(range(len(s)) for s in strips)) if legal(p)}
        self.assertEqual(poses, set(wb.poses(wb.arrow_board(3, [(0, 1), (1, 2)]))))
        self.assertEqual(len(poses), 44)
        start, goal = (1, 0, 1)*2, (0, 1, 2)*2
        town = {p for p in poses if all([c == 'N' for c in r] == [False, True, False] for r in rows(p))}
        for cells, answer in ((poses, 14), (poses-town, None)):
            cost, todo = {start: 0}, [start]
            for p in todo:
                for q in steps(p):
                    if q in cells and q not in cost:
                        cost[q] = cost[p]+1
                        todo.append(q)
            self.assertEqual(cost.get(goal), answer)
        self.assertTrue(all('N' in r for p in poses for r in rows(p)))

    def test_arrow_board(self):
        """Triangle-free graphs, all labelled ones up to four states and four with five states."""
        five = [[(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], [(0, 2), (2, 4), (1, 4), (1, 3), (0, 3)],
                [(a, b) for a in (0, 1) for b in (2, 3, 4)], [(2, 0), (2, 1), (2, 3), (2, 4)]]
        cases = [(n, e) for n in range(2, 5) for e in labelled(n) if triangle_free(n, e)]+[(5, e) for e in five]
        for n, edges in cases:
            m, poses, at = self.space(n, edges)
            for v in range(n):
                station = [p for p in poses if at[p] == v]
                self.assertEqual(cubes(station), [1])
            found = Counter()
            for c in parts([p for p in poses if at[p] is None], steps):
                found[tuple(sorted({at[q] for p in c for q in steps(p) if q in at}-{None}))] += 1
                if n < 5:
                    self.assertEqual(cubes(c), [1])
            self.assertEqual(found, Counter(tuple(sorted(e)) for e in edges))
            self.assertTrue(all(None in (at[p], at[q]) or at[p] == at[q] for p in poses for q in steps(p) if q in at))
            whole = len(parts(range(n), lambda v: {b for e in edges for a, b in (e, e[::-1]) if a == v}))
            loops = len(edges)-n+whole
            self.assertEqual(cubes(poses), [whole, loops] if loops else [whole])

    def test_triangle_is_different(self):
        _, poses, _ = self.space(3, [(0, 1), (1, 2), (0, 2)])
        self.assertEqual(cubes(poses), [1, 2, 1])               # neither a filled nor a hollow triangle

    def prices(self, poses, read, start):
        """Least number of visible moves to every pose. Slides that do not change the reading are free."""
        cost, now, level = {start: 0}, [start], 0
        while now:
            todo = list(now)
            while todo:
                p = todo.pop()
                for q in steps(p):
                    if q in poses and q not in cost and read(p) == read(q):
                        cost[q] = level
                        now.append(q)
                        todo.append(q)
            level += 1
            later = {q for p in now for q in steps(p) if q in poses and q not in cost}
            cost.update(dict.fromkeys(later, level))
            now = list(later)
        return cost

    def compare(self, n, edges, poses, read, price):
        home = [tuple(int(j == i) for j in range(n))*2 for i in range(n)]
        d, _ = far(n, edges, 0)
        cost = self.prices(poses, read, min(p for p in poses if read(p) == home[0]))
        for i in range(1, n):
            self.assertEqual({cost.get(p) for p in poses if read(p) == home[i]}, {price(d[i]) if i in d else None})

    def test_visible_moves(self):
        """2d+2 with a press on each side of the plain board. 4d when each side is a chain with posts between its bars."""
        for n in (3, 4):
            gate = wb.press(n)
            for edges in graphs(n):
                fine = {(a, b) for e in edges for a, b in (e, e[::-1])} | {(i, i) for i in range(n)}
                rows = {y: hidden(gate.tracks, gate.clash, y) for k in range(1, n+1) for y in combinations(range(n), k)}
                poses = {tuple(int(i in s) for i in range(n))+tuple(int(i in t) for i in range(n))+g+h for s in rows
                         for t in rows if all((a, b) in fine for a in s for b in t) for g in rows[s] for h in rows[t]}
                self.compare(n, edges, poses, lambda p: p[:2*n], lambda d: 2*d+2)
                m = wb.arrow_board(n, edges)
                self.compare(n, edges, set(wb.poses(m)), lambda p: tuple(int(a == s-1) for a, s in zip(p, m.size)), lambda d: 4*d)


if __name__ == '__main__':
    unittest.main()
