"""Brute-force checks of the two machines in research/bars/three_mazes_lean.md.

The checks of the machines use the set of legal poses alone. They cut a machine at chosen poses, flood what
is left and compare the pieces with the graph, so they do not repeat the definitions of stations in Lean.
One more test checks the parity rules for paths that proofs/TwoPositions.lean uses.
"""
from collections import Counter
from itertools import combinations, product
import random
import unittest

if __package__:
    from .three_mazes_lean import (Arc, board, comb, disjoint, drawing, gate, gate_machine, knot, machine,
                                   neighbours, one_maze, weave, wide)
else:
    from three_mazes_lean import (Arc, board, comb, disjoint, drawing, gate, gate_machine, knot, machine,
                                  neighbours, one_maze, weave, wide)

FIVE = [(0, 1, 'up'), (1, 2, 'up'), (2, 3, 'up'), (3, 4, 'up'), (1, 3, 'up'), (0, 3, 'up'), (0, 4, 'up'),
        (2, 4, 'down'), (1, 4, 'down'), (0, 2, 'front')]
WELLS = [(0, 1, 'up'), (2, 3, 'up'), (3, 4, 'up'), (4, 5, 'up'), (1, 3, 'up'), (1, 5, 'up'), (0, 2, 'down'),
         (2, 5, 'down'), (0, 4, 'front')]
K5 = 5, list(combinations(range(5), 2))
K33 = 6, [(a, b) for a in range(3) for b in range(3, 6)]
LOOPS = 3, [(0, 0), (0, 1), (1, 0), (2, 2), (2, 2)]
PETERSEN = 10, [e for i in range(5) for e in ((i, (i+1) % 5), (i, i+5), (i+5, (i+2) % 5+5))]
TRIANGLE = 3, [(0, 1), (1, 2), (2, 0)]


def graphs(count, seed):
    """Fixed graphs and random multigraphs with loops, parallel edges and isolated vertices."""
    yield from (K5, K33, LOOPS, PETERSEN, TRIANGLE, (1, []), (4, []), (1, [(0, 0)]), (2, [(1, 0)]*3))
    rng = random.Random(seed)
    for _ in range(count):
        n = rng.randint(1, 6)
        yield n, [(rng.randrange(n), rng.randrange(n)) for _ in range(rng.randint(0, 8))]


def pieces(poses):
    """The connected pieces of a set of poses."""
    left, found = set(poses), []
    while left:
        todo = [left.pop()]
        piece = set(todo)
        while todo:
            for q in neighbours(todo.pop()):
                if q in left:
                    left.discard(q)
                    piece.add(q)
                    todo.append(q)
        found.append(piece)
    return found


def steps(poses):
    return sum(q in poses for p in poses for q in neighbours(p))//2


def squares(poses):
    """Legal unit squares, counted at their lowest corner."""
    shift = {p: [tuple(a+(i == j) for j, a in enumerate(p)) for i in range(3)] for p in poses}
    return sum(shift[p][i] in poses and shift[p][j] in poses and shift[shift[p][i]][j] in poses
               for p in poses for i, j in ((0, 1), (0, 2), (1, 2)))


def straight(legal, start, goal, limit):
    """All plays of at most limit steps from start to goal that never undo the step before."""
    stack = [(start,)]
    while stack:
        play = stack.pop()
        if play[-1] == goal:
            yield play
        if len(play) <= limit:
            stack += [play+(q,) for q in neighbours(play[-1]) if q in legal and q not in play[-2:-1]]


class Machines(unittest.TestCase):
    def check_trees(self, found):
        for piece in found:
            self.assertEqual(steps(piece), len(piece)-1)

    def where(self, found, pose):
        return next(i for i, piece in enumerate(found) if pose in piece)

    def check_plays(self, plays, heads, edges, start, goal):
        """Different plays trace different walks from start to goal that never turn back."""
        traces = set()
        for play in plays:
            trace = tuple(heads[s] for s in zip(play, play[1:]) if s in heads)
            self.assertNotIn(trace, traces)
            traces.add(trace)
            at = start
            for k, (e, forward) in enumerate(trace):
                ends = edges[e] if forward else edges[e][::-1]
                self.assertEqual(at, ends[0])
                self.assertFalse(k and trace[k-1] == (e, not forward))
                at = ends[1]
            self.assertEqual(at, goal)
        return traces


class OneMaze(Machines):
    """One free board and the same fixed comb twice."""

    def test_every_graph(self):
        for n, edges in graphs(40, 2):
            legal, m = one_maze(n, edges).legal, len(edges)
            self.assertEqual(len(legal), 12*n*m+n+7*m)
            self.assertEqual(squares(legal), 0)
            self.assertTrue(all(0 <= x <= 4*n and 0 <= y <= 4*m and 0 <= z <= 2 for x, y, z in legal))
            cells = {p for p in legal if p[2] == 1}
            self.assertEqual(len(cells), 2*m)
            found = pieces(legal-cells)
            self.check_trees(found)
            name = {self.where(found, (4*v+1, 0, 0)): ('vertex', v) for v in range(n)}
            name |= {self.where(found, (0, 4*e+1, 2)): ('edge', e) for e in range(m)}
            self.assertEqual((len(name), len(found)), (n+m, n+m))
            owner = {p: name[i] for i, piece in enumerate(found) for p in piece}
            ends = Counter()
            for p in cells:
                (_, e), (_, v) = sorted(owner[q] for q in neighbours(p) if q in legal)
                ends[e, v] += 1
            self.assertEqual(ends, Counter((e, v) for e, pair in enumerate(edges) for v in pair))

    def test_example_in_the_note(self):
        n, edges = TRIANGLE
        legal, pose = one_maze(n, edges).legal, [1, 0, 0]
        for axis, to in ((1, 3), (0, 2), (2, 2), (0, 1), (1, 1), (0, 7), (1, 2), (2, 0), (1, 1), (0, 5)):
            while pose[axis] != to:
                pose[axis] += 1 if to > pose[axis] else -1
                self.assertIn(tuple(pose), legal)
        self.assertEqual(pose, [5, 1, 0])

    def test_one_play_for_each_walk(self):
        n, edges = TRIANGLE
        legal = one_maze(n, edges).legal
        heads = {}
        for e, (_, b) in enumerate(edges):
            high, low = (4*b+3, 4*e+2, 1), (4*b+3, 4*e+2, 0)
            heads[high, low], heads[low, high] = (e, True), (e, False)
        plays = list(straight(legal, (1, 0, 0), (5, 0, 0), 150))
        traces = self.check_plays(plays, heads, edges, 0, 1)
        # around the triangle there is one such walk for each number of passages not divisible by three
        self.assertEqual(sorted(map(len, traces)), [1, 2, 4, 5])

    def test_board_has_islands(self):
        """A groove made of unit segments and unit squares. Its holes are islands that need a floor."""
        def holes(groove):
            self.assertEqual(len(pieces(groove)), 1)
            return 1-len(groove)+steps(groove)-squares(groove)
        for n, edges in graphs(40, 3):
            m, plan = len(edges), board(n, edges)
            if m:
                groove = {(x, y, 0) for x in range(4*n+1) for y in range(4*m+1) if plan(x, y)}
                self.assertEqual(holes(groove), (n-1)*(m-1))
            self.assertEqual(holes({(t, h, 0) for t in range(4*n+1) for h in range(3) if comb(t, h)}), 0)

    def test_rules_are_needed(self):
        n, edges = K33
        sides = range(4*n+1), range(4*len(edges)+1), range(3)
        loose = machine(board(n, edges), lambda x, z: comb(x, 2-z), lambda y, z: z == 2 or comb(y, z), *sides)
        self.assertEqual(len(pieces({p for p in loose.legal if p[2] == 2})), 1)
        # a single cell right beside a street lets two bars move independently
        plan = board(n, edges)
        near = machine(lambda x, y: plan(x, y) or (x, y) == (2, 2), lambda x, z: comb(x, 2-z), comb, *sides)
        self.assertGreater(squares(near.legal), 0)


class TwoPositions(unittest.TestCase):
    """The parity rules behind proofs/TwoPositions.lean, on random paths in a small grid."""

    def walk(self, rng, free):
        path = [rng.choice(sorted(free))]
        for _ in range(rng.randint(0, 25)):
            x, y = path[-1]
            path.append(rng.choice([q for q in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)) if q in free] or path[-1:]))
        return [p for i, p in enumerate(path) if i == 0 or p != path[i-1]]

    def test_parity_rules(self):
        def right(p, path):
            return sum(a[0] == b[0] > p[0] and min(a[1], b[1]) == p[1] for a, b in zip(path, path[1:]))

        def left(p, path):
            return sum(a[0] == b[0] < p[0] and max(a[1], b[1]) == p[1] for a, b in zip(path, path[1:]))

        def above(p, a):
            return a[1] > p[1] or a[1] == p[1] and a[0] < p[0]
        rng, grid, odd = random.Random(5), set(product(range(6), repeat=2)), 0
        for _ in range(3000):
            first = self.walk(rng, grid)
            free = grid-set(first)
            second = self.walk(rng, free)
            for p in free:
                self.assertEqual((right(p, first)+left(p, first)+above(p, first[0])+above(p, first[-1])) % 2, 0)
            sides = [f(p, path) for f, path, other in ((right, first, second), (left, second, first))
                     for p in (other[0], other[-1])]
            self.assertEqual(sum(sides) % 2, 0)
            odd += any(s % 2 for s in sides)
        self.assertGreater(odd, 100)


class Gate(Machines):
    """Two free mazes and the fixed gate."""

    def cut(self, legal, arcs, edges):
        """Delete the middle pose of each given arc. Return the pieces and those at both sides of each cut."""
        place = {'up': lambda x, t: (x, t, 0), 'down': lambda x, t: (x, -t, 0),
                 'front': lambda x, t: (x, 0, t), 'back': lambda x, t: (x, 0, -t)}
        gaps = [place[a.page](a.left+a.right, a.height) for a in edges]
        found = pieces(legal-set(gaps))
        self.check_trees(found)
        name = {p: i for i, piece in enumerate(found) for p in piece}
        return found, [[name[q] for q in neighbours(g) if q in legal] for g in gaps]

    def test_every_graph(self):
        for n, edges in graphs(40, 1):
            points, arcs = weave(n, edges)
            legal, m = gate_machine(n, edges).legal, len(edges)
            self.assertTrue(disjoint(points, arcs))
            self.assertEqual(squares(legal), 0)
            self.assertTrue(all(0 <= x <= 2*(2*m+1)*n-2 and abs(y) <= 2*n+1 and 0 <= z <= 3 for x, y, z in legal))
            found, sides = self.cut(legal, arcs, arcs[len(arcs)-m:])
            owner = {self.where(found, (2*knot(n, s, v), 1, 1)): v for v in range(n) for s in range(2*m+1)}
            self.assertEqual((len(owner), len(found)), (n, n))
            for v in range(n):
                self.assertEqual({owner[self.where(found, (2*knot(n, s, v), 1, 1))] for s in range(2*m+1)}, {v})
            self.assertEqual([sorted(owner[i] for i in side) for side in sides], [sorted(e) for e in edges])

    def test_sizes(self):
        sizes = [len(gate_machine(*g).legal) for g in (K5, K33, LOOPS, (3, []))]
        self.assertEqual(sizes, [2755, 3405, 600, 15])

    def test_small_drawings(self):
        for points, arcs, size in ((5, wide(FIVE), 117), (6, wide(WELLS), 129)):
            self.assertTrue(disjoint(points, arcs))
            legal = drawing(points, arcs).legal
            self.assertEqual((len(legal), squares(legal)), (size, 0))
            found, sides = self.cut(legal, arcs, arcs)
            owner = {self.where(found, (2*p, 1, 1)): p for p in range(points)}
            self.assertEqual((len(owner), len(found)), (points, points))
            self.assertEqual([sorted(owner[i] for i in side) for side in sides], [[a.left, a.right] for a in arcs])

    def test_one_play_for_each_walk(self):
        arcs = wide(FIVE)
        legal, heads = drawing(5, arcs).legal, {}
        for i, (a, b, page, h) in enumerate(arcs):
            bar = [{'up': (x, h, 0), 'down': (x, -h, 0), 'front': (x, 0, h)}[page] for x in (2*b-1, 2*b)]
            heads[bar[0], bar[1]], heads[bar[1], bar[0]] = (i, True), (i, False)
        plays = list(straight(legal, (0, 1, 1), (8, 1, 1), 62))
        self.assertEqual(len(plays), 493)
        traces = self.check_plays(plays, heads, [a[:2] for a in arcs], 0, 4)
        self.assertEqual(Counter(len(t) for t in traces if len(t) < 3), {1: 1, 2: 3})

    def test_rules_are_needed(self):
        def chi(points, arcs, rule=gate):
            m = drawing(points, arcs)
            legal = {p for p in product(range(-1, 2*points), range(-9, 10), range(-9, 10))
                     if m.xy(p[0], p[1]) and m.xz(p[0], p[2]) and rule(p[1], p[2])}
            return len(legal)-steps(legal), squares(legal)
        good = [Arc(0, 1, 'up', 3), Arc(1, 2, 'up', 3), Arc(0, 2, 'up', 5)]
        self.assertEqual(chi(3, good), (0, 0))
        # at height three the middle point stays apart, at height two the arc touches its door
        self.assertEqual(chi(3, [Arc(0, 2, 'up', 3)])[0], 2)
        self.assertEqual(chi(3, [Arc(0, 2, 'up', 2)])[0], 1)
        # arcs one unit apart let two bars move independently
        self.assertGreater(chi(3, good[:2]+[Arc(0, 2, 'up', 4)])[1], 0)
        # with the fourth corner every spine point gains a loop
        self.assertEqual(chi(3, good, lambda y, z: gate(y, z) or (y, z) == (-1, -1))[0], -3)


if __name__ == '__main__':
    unittest.main()
