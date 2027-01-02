"""Rebuild graphs from the three faces cut by cube_travel.py. The scan, the cut at the doors and the contraction check are
separate from the compiler. Poses that no play can reach are counted against the formula in research/cube_travel.md."""
from collections import Counter
from math import log2, sqrt
import random
import unittest

if __package__:
    from . import cube_travel as ct
    from .test_three_mazes import parts, neighbours, squares, collapses, HEAWOOD, K33, PETERSEN, complete
else:
    import cube_travel as ct
    from test_three_mazes import parts, neighbours, squares, collapses, HEAWOOD, K33, PETERSEN, complete


def scan(xy, xz, yz):
    beside = {}
    for y, z in yz:
        beside.setdefault(z, set()).add(y)
    under = {}
    for x, y in xy:
        under.setdefault(x, set()).add(y)
    return {(x, y, z) for x, z in xz for y in under.get(x, set()) & beside.get(z, set())}


class CubeTravel(unittest.TestCase):
    def test_any_line_system(self):
        """Reachable poses contract to the graph of posts and rails. The rest are isolated."""
        rng = random.Random(4)
        for _ in range(60):
            wide, deep, low, high = size = tuple(rng.randrange(1, 5) for _ in range(4))
            share = rng.random()

            def some(a, b):
                return {(i, j) for i in range(a) for j in range(b) if rng.random() < share}
            lines = ct.Lines(size, some(wide, deep), some(deep, low), some(wide, high), some(wide, low), some(deep, high))
            xy, xz, yz = ct.faces(lines)
            poses = scan(xy, xz, yz)
            links = Counter()
            for i, j in lines.posts:
                links.update((('p', i, j), ('x', j, k)) for jj, k in lines.xrails if jj == j and (i, k) in lines.xnotches)
                links.update((('p', i, j), ('y', i, l)) for ii, l in lines.yrails if ii == i and (j, l) in lines.ynotches)
            middle = {(5*i+3, 5*j+1, 3*k+1): ('x', i, j, k) for i, j in lines.posts for k in range(low)}
            middle.update({(5*i+1, 5*j+3, 3*(low+l)+1): ('y', i, j, l) for i, j in lines.posts for l in range(high)})
            cut = {p for p in poses if p in middle}
            name, lonely = {}, 0
            for s in parts(poses-cut):
                x, y, z = p = min(s)
                # a post runs along z at (2,2), an x-rail along x at y = 0, a y-rail along y at x = 0 (remainders modulo 5)
                spans = [max(q[i] for q in s)-min(q[i] for q in s) for i in range(3)]
                if spans == [0, 0, 0] and (x % 5, y % 5, z % 3) in ((0, 2, 0), (2, 0, 0)) and (z//3 < low) == (x % 5 == 0):
                    lonely += 1
                    continue
                i = max(range(3), key=lambda t: spans[t])
                label = {2: ('p', x//5, y//5), 0: ('x', y//5, z//3), 1: ('y', x//5, z//3-low)}[i]
                self.assertNotIn(label, name.values())
                self.assertTrue(collapses(s))
                name.update(dict.fromkeys(s, label))
            got = Counter()
            for p in cut:
                near = [q for q in neighbours(p) if q in poses]
                self.assertEqual(len(near), 2)
                got[tuple(sorted((name[q] for q in near), key=lambda t: 'pxy'.index(t[0])))] += 1
            self.assertEqual(got, links)
            self.assertEqual(set(name.values()), {('p',)+t for t in lines.posts} | {('x',)+t for t in lines.xrails} | {('y',)+t for t in lines.yrails})
            self.assertEqual(lonely, wide*deep*(low+high))

    def audit(self, n, edges, a=None, b=None):
        lines, homes, doors = ct.compile_graph(n, edges, a, b)
        xy, xz, yz = ct.faces(lines)
        poses = scan(xy, xz, yz)
        poses = {p for p in poses if any(q in poses for q in neighbours(p))}
        name = {}
        pieces = parts(poses-doors)
        for v, home in homes.items():
            own, = [s for s in pieces if home in s]
            name.update(dict.fromkeys(own, ('v', v)))
            self.assertTrue(collapses(own))
        self.assertEqual(len(set(name.values())), n)
        ends = []
        for c in parts(poses-set(name)):
            touch = [name[q][1] for p in c for q in neighbours(p) if q in name]
            self.assertTrue(collapses(c))
            self.assertEqual(len(touch), 2)
            ends.append(tuple(sorted(touch)))
            self.assertEqual(sum(p in doors for p in c), 2)
        self.assertEqual(Counter(ends), Counter(tuple(sorted(e)) for e in edges))
        for four in squares(poses):
            self.assertEqual(len({name.get(q) for q in four}), 1)
        size = tuple(max(q[i] for face, i in pair for q in face)
                     for pair in (((xy, 0), (xz, 0)), ((xy, 1), (yz, 0)), ((xz, 1), (yz, 1))))
        self.assertEqual(size, ct.travel(*lines.size))
        strands = len(edges)*2+n-len({v for e in edges for v in e})
        if a is None and strands > 1:
            self.assertLessEqual(max(size), 40*sqrt(2*strands*(1+log2(strands))))
        return len(poses)

    def test_graphs(self):
        rng = random.Random(6)
        for case in (K33, (1, []), (1, [(0, 0)]), (3, [(0, 1)]*3+[(2, 2)])):
            self.audit(*case)
        for shape in ((1, 1), (2, 1), (1, 2)):
            for _ in range(4):
                room = 1 << sum(shape)
                n = rng.randrange(1, room)
                edges = [(rng.randrange(n), rng.randrange(n)) for _ in range(room//2)]
                while 2*len(edges)+n-len({v for e in edges for v in e}) > room:
                    edges.pop()
                self.audit(n, edges, *shape)

    def test_bound_for_all_sizes(self):
        for strands in list(range(2, 3000))+[2**k+d for k in range(12, 40) for d in (0, 1)]:
            a, b = ct.shape(strands)
            self.assertGreaterEqual(1 << a+b, strands)
            self.assertLessEqual(max(ct.travel(*ct.counts(a, b))), 40*sqrt(2*strands*(1+log2(strands))))

    def test_network(self):
        rng = random.Random(2)
        for bits in range(1, 7):
            for _ in range(10):
                out, order = list(range(1 << bits)), list(range(bits))
                rng.shuffle(out)
                rng.shuffle(order)
                plan = ct.switches(out, order)
                self.assertEqual([c for c, _ in plan], order+order[-2::-1] if bits > 1 else order)
                at = list(range(1 << bits))
                for c, flips in plan:
                    at = [p ^ (1 << c if s in flips else 0) for s, p in enumerate(at)]
                    self.assertEqual(len(set(at)), len(at))
                self.assertEqual(at, out)


if __name__ == '__main__':
    unittest.main()
