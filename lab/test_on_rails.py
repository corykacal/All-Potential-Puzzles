"""Checks of research/bars/on_rails.md.

The machine is rebuilt from its forbidden pairs and searched for legal squares. The step of the proof that reads a puzzle
from a graph of poses is tried on small graphs with every choice of stations, and the count is checked in numbers.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import lgamma, log, log2
import random
import unittest

if __package__:
    from . import weave_board as wb
    from .test_relay_bars import labelled, plays, steps
    from .test_weave_board import cubes, graphs, parts
else:
    import weave_board as wb
    from test_relay_bars import labelled, plays, steps
    from test_weave_board import cubes, graphs, parts

BOARD = """
10   . # # . . # . .
 9   . # # . # # . #
 8   . . . . . . . .
 7   . # # . # # . #
 6   . . # . . # . #
 5   . # # . # # . #
 4   . . . . . . . .
 3   . # # . # # . #
 2   . . # . # # . .
 1   . # # . # # . #
 0   . . . . . . . .
"""


def squares(poses):
    """Legal squares, found from two different steps at their lowest corner."""
    count = 0
    for p in poses:
        up = [i for i in range(len(p)) if p[:i]+(p[i]+1,)+p[i+1:] in poses]
        count += sum(p[:i]+(p[i]+1,)+p[i+1:j]+(p[j]+1,)+p[j+1:] in poses for i, j in combinations(up, 2))
    return count


def merge(n, edges, used):
    """Contract the used edges of a multigraph. None if they contain a loop, else the classes and the other edges."""
    root = list(range(n))

    def top(v):
        while root[v] != v:
            v = root[v]
        return v
    for e in used:
        a, b = top(edges[e][0]), top(edges[e][1])
        if a == b:
            return None
        root[a] = b
    names = {v: i for i, v in enumerate(sorted({top(v) for v in range(n)}))}
    return len(names), [(names[top(a)], names[top(b)]) for e, (a, b) in enumerate(edges) if e not in used]


def puzzles(n, edges):
    """Every puzzle with at least three moves at each state that arises by contracting edges, up to names."""
    out = set()
    for bits in range(1 << len(edges)):
        got = merge(n, edges, {e for e in range(len(edges)) if bits >> e & 1})
        if got is None:
            continue
        k, rest = got
        pairs, moves = {frozenset(e) for e in rest}, Counter(v for e in rest for v in e)
        if len(pairs) < len(rest) or any(len(e) < 2 for e in pairs) or min(moves.values(), default=0) < 3:
            continue
        out.add((k, min(tuple(sorted(tuple(sorted((g[a], g[b]))) for a, b in rest)) for g in permutations(range(k)))))
    return out


def core(n, edges):
    """Remove dead ends and replace every chain by one edge. Returns the edges between the remaining points."""
    edges = [tuple(e) for e in edges]
    while True:
        ends = Counter(v for e in edges for v in e)
        v = next((v for v in ends if ends[v] < 3 and sum(v in e for e in edges) == ends[v]), None)
        if v is None:
            names = {v: i for i, v in enumerate(sorted(ends))}
            return len(names), [(names[a], names[b]) for a, b in edges]
        here = [e for e in edges if v in e]
        for e in here:
            edges.remove(e)
        if len(here) == 2:
            edges.append(tuple(sum(e)-v for e in here))


class Machine(unittest.TestCase):
    def on_rails(self, m, n, edges):
        poses = set(wb.poses(m))
        self.assertEqual(squares(poses), 0)
        plays(self, poses, m.sign, n, edges, False)
        for v in range(n):                                      # connected, and one step less than poses
            station = {p for p in poses if m.sign(p) == v}
            self.assertEqual(sum(q in station for p in station for q in steps(p))//2, len(station)-1)
        return poses

    def test_every_small_puzzle(self):
        for n in range(1, 6):
            for edges in labelled(n) if n < 5 else graphs(n):
                m = wb.rails(n, edges)
                self.assertEqual(m.size, (3*n-1, 4*n-1, 3))
                poses = self.on_rails(m, n, edges)
                self.assertEqual(len(poses), 10*n*n+n+3*len(edges))
                self.assertEqual(sum(m.sign(p) is None for p in poses), len(edges))

    def test_second_arc_doubles(self):
        rng = random.Random(4)
        for _ in range(20):
            n = rng.randrange(2, 6)
            arcs = [(i, j) for i in range(n) for j in range(n) if i != j and rng.random() < .4]
            self.on_rails(wb.rails(n, arcs), n, arcs)

    def test_any_number_of_bars(self):
        rng = random.Random(5)
        for n in (2, 3, 4):
            for bars in range(3, 6*n):
                for edges in labelled(n) if n < 3 else [[e for e in combinations(range(n), 2) if rng.random() < .6]]:
                    m = wb.woven(n, edges, bars//2, (bars-1)//2, wb.rails)
                    self.assertEqual(len(m.size), bars)
                    self.assertLessEqual(bars*max(m.size), 26*n)
                    self.on_rails(m, n, edges)

    def test_corollary_in_numbers(self):
        def longest(size, pieces):
            marks = [size*t//pieces for t in range(pieces+1)]
            return max(b-a+(t > 0)+(t < pieces-1) for t, (a, b) in enumerate(zip(marks, marks[1:])))
        for n in range(1, 90):
            for bars in range(3, 6*n):
                top = max(longest(3*n-1, bars//2), longest(4*n-1, (bars-1)//2), 3)
                self.assertLessEqual(bars*top, 26*n)

    def test_round_trip(self):
        """The board of the note. Two round trips from home without undone steps, with 64 slides each."""
        rows = {int(line.split()[0]): line.split()[1:] for line in BOARD.strip().splitlines()}
        m = wb.rails(3, [(0, 1), (1, 2), (2, 0)])
        self.assertEqual(m.no[0, 1], {(x, y) for y, row in rows.items() for x, c in enumerate(row) if c == '#'})

        def open_(x, y, z):
            return (rows[y][x] == '.' and (x not in (2, 5) if z == 0 else y not in (3, 7) if z == 2
                                           else x in (1, 4, 7) and y in (2, 6, 10)))
        poses = {p for p in product(range(8), range(11), range(3)) if open_(*p)}
        self.assertEqual(poses, set(wb.poses(m)))
        home, trips = (0, 2, 0), []
        todo = [(home, None, 0)]
        for p, last, length in todo:                            # all plays that never undo the step before
            for q in steps(p):
                if q in poses and q != last:
                    if q == home:
                        trips.append(length+1)
                    else:
                        todo.append((q, p, length+1))
        self.assertEqual(trips, [64, 64])


class Law(unittest.TestCase):
    def test_reading_a_puzzle_from_a_graph(self):
        """Stations may be chosen in any way. The dead ends and chains never matter, and few puzzles can arise."""
        prism = 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]
        houses = 6, [(a, b) for a in range(3) for b in range(3, 6)]
        wheel = 5, [(0, 1), (1, 2), (2, 3), (3, 0)]+[(i, 4) for i in range(4)]
        four = 4, list(combinations(range(4), 2))
        rng, found = random.Random(8), set()
        for n, edges in (four, wheel, prism, houses):
            for _ in range(4):
                size, graph = n, [list(e) for e in edges]
                while len(graph) < min(len(edges)+4, 12):       # cut an edge in two or add a dead end
                    if rng.random() < .5:
                        e = rng.choice(graph)
                        graph.append([size, e[1]])
                        e[1] = size
                    else:
                        graph.append([rng.randrange(size), size])
                    size += 1
                small = core(size, graph)
                loops = len(graph)-size+1
                self.assertLessEqual(len(small[1]), 3*(loops-1))
                self.assertEqual(len(small[1])-small[0]+1, loops)
                all_ = puzzles(size, graph)
                self.assertEqual(all_, puzzles(*small))
                self.assertLessEqual(len(all_), 8**(loops-1))
                self.assertTrue(all(len(g)-k+1 == loops for k, g in all_))
                found |= all_
        self.assertGreater(len(found), 3)
        cube = 8, [(a, a ^ 1 << k) for a in range(8) for k in range(3) if a < a ^ 1 << k]
        self.assertEqual(len(puzzles(*cube)), 5)

    def test_bound_in_numbers(self):
        for n in list(range(6, 400))+[1000, 4000, 10**5]:
            names = lgamma(n+1)/log(2)
            pairs = n*(n-1)//2-3*(n-3)
            exact = 2*(pairs*log2(9/8)-3*(2*n-9)-names)
            self.assertAlmostEqual(exact/n/n, (log2(9/8)*(n*n-7*n+18)-12*n+54-2*names)/n/n)
            self.assertGreater(exact, .1699*n*n-2*n*log2(n)-14*n)
            if n >= 4000:
                self.assertGreater(exact, (.4*n)**2)

    def test_same_contacts_two_puzzles(self):
        """A flat window and a third bar without any rule. Nine crossings in a flat net, or K33 with other stations."""
        poses = {(x, y, z) for x, y in product(range(9), repeat=2) if x in (0, 4, 8) or y in (0, 4, 8) for z in range(3)}
        self.assertGreater(squares(poses), 0)
        flat = {(x, y, z): (x, y) for x, y in product((0, 4, 8), repeat=2) for z in range(3)}
        name = {**{(4, y, 0): 'a' for y in (3, 4, 5)}, **{(4, y, z): 'a' for y in (2, 6) for z in range(3)},
                **{(x, 4, 2): 'b' for x in (3, 4, 5)}, **{(x, 4, z): 'b' for x in (2, 6) for z in range(3)}}
        for v, (x, y) in {'N': (4, 8), 'S': (4, 0), 'E': (8, 4), 'W': (0, 4)}.items():
            name.update({(x, y, z): v for z in range(3)})
        net = [((x, y), (x+4*(d == 0), y+4*(d == 1))) for x, y in product((0, 4, 8), repeat=2) for d in (0, 1)]
        sides = ('a', 'E', 'W'), ('b', 'N', 'S')
        for at, moves in ((flat, [e for e in net if max(e[1]) < 9]), (name, product(*sides))):
            for v in set(at.values()):
                self.assertEqual(len(parts([p for p in at if at[p] == v], steps)), 1)
            links = Counter()
            for c in parts(poses-set(at), steps):
                links[frozenset(at[q] for p in c for q in steps(p) if q in at)] += 1
            self.assertEqual(links, Counter(frozenset(e) for e in moves))
            self.assertTrue(all(at[p] == at[q] for p in at for q in steps(p) if q in at))
        self.assertEqual(cubes(poses), [1, 4])


if __name__ == '__main__':
    unittest.main()
