"""One fixed travel limit and one dial for graph filtrations. See twin_bound.md."""
from collections import Counter
from itertools import pairwise
from random import Random
import unittest

if __package__:
    from .axis_graph import compress
else:
    from axis_graph import compress


def gate(births, links):
    """Return station marks and closed gate rectangles (y0,y1,z0,z1)."""
    links = tuple(links)
    order, joins, loops = compress(len(births), links)
    if any(type(t) is not int or t < 0 for t in births):
        raise ValueError("Use nonnegative integer station times")
    if any(t < max(births[a], births[b]) for a, b, t in links):
        raise ValueError("Both stations must be present for a link")
    top = 7*(1+max(*births, *(t for a, b, t in links), 0))
    batches = Counter(loops)
    width = [0]*len(births)
    for (v, _), r in batches.items():
        width[v] = max(width[v], r)
    marks = {}
    rects = []
    y = 0
    for v in order:
        z = 7*births[v] + 1
        marks[v] = y, z
        rects.append((y, y+1, z, top))
        y += 2*width[v] + 3
    for (v, w), t in zip(pairwise(order), joins):
        if t is not None:
            rects.append((marks[v][0]+1, marks[w][0], 7*t+5, 7*t+6))
    for (v, t), r in batches.items():
        y = marks[v][0]+1
        z = 7*t+1
        rects.extend([(y, y+2*r+1, z, z+1), (y, y+2*r+1, z+2, z+3)])
        rects.extend((y+2*i, y+2*i+1, z+1, z+2) for i in range(r+1))
    return marks, tuple(rects)


def housing(births, links):
    """Two rooms and the extruded gate in legal center coordinates."""
    marks, rects = gate(births, links)
    room = (0, max(r[1] for r in rects), 0, max(r[3] for r in rects))
    return marks, ((-3, -1, *room), (1, 3, *room)) + tuple((-1, 1, *r) for r in rects)


def reachability(adj):
    unseen = set(adj)
    while unseen:
        component = set()
        search = [unseen.pop()]
        while search:
            v = search.pop()
            component.add(v)
            for w in adj[v]:
                if w in unseen:
                    unseen.remove(w)
                    search.append(w)
        yield component


def observed(marks, rects, t, quarter):
    """Independent cubical check on the clipped y,z union in quarter-height units."""
    squares = {(y, z) for a, b, c, d in rects for y in range(a, b)
               for z in range(4*c, min(4*d, 28*t + quarter))}
    adj = {}
    for y, z in squares:
        corners = [(y, z), (y+1, z), (y+1, z+1), (y, z+1), (y, z)]
        for a, b in pairwise(corners):
            adj.setdefault(a, set()).add(b)
            adj.setdefault(b, set()).add(a)
    out = {}
    for vertices in reachability(adj):
        labels = frozenset(v for v, (y, z) in marks.items() if (y, 4*z) in vertices)
        if not labels:
            raise AssertionError("Unmarked component")
        e = sum(len(adj[x]) for x in vertices)//2
        out[labels] = 1 - len(vertices) + e - len(vertices & squares)
    return out


def requested(births, links, t):
    adj = {v: set() for v, start in enumerate(births) if start <= t}
    for a, b, birth in links:
        if birth <= t:
            adj[a].add(b)
            adj[b].add(a)
    return {frozenset(c): 1-len(c)+sum(a in c and s <= t for a, _, s in links)
            for c in reachability(adj)}


class GateTest(unittest.TestCase):
    def check_diagram(self, births, links):
        marks, rects = gate(births, links)
        self.assertLessEqual(len(rects), len(births)+4*len(links))
        for t in range(max(d for _, _, _, d in rects)//7):
            for quarter in (25, 26, 27):
                self.assertEqual(observed(marks, rects, t, quarter), requested(births, links, t))

    def test_merge(self):
        births = [0, 1]
        links = [(0, 0, 0), (1, 1, 1), (0, 1, 2)]
        self.check_diagram(births, links)
        marks, boxes = housing(births, links)
        self.assertEqual(marks, {0: (0, 1), 1: (5, 8)})
        self.assertEqual(len(boxes), 13)
        self.assertEqual(requested(births, links, 2), {frozenset((0, 1)): 2})

    def test_diagrams(self):
        self.check_diagram([3], [])
        self.check_diagram([1, 0, 0], [(0, 1, 2)]*4 + [(1, 0, 1), (2, 2, 0)])
        rng = Random(121)
        for _ in range(50):
            n = rng.randint(1, 5)
            births = [rng.randrange(4) for _ in range(n)]
            links = []
            for _ in range(rng.randrange(10)):
                i, j = rng.randrange(n), rng.randrange(n)
                links.append((i, j, rng.randint(max(births[i], births[j]), 4)))
            self.check_diagram(births, links)
        with self.assertRaises(ValueError):
            gate([0, 2], [(0, 1, 1)])

    def test_fixed_axis(self):
        # s and r are the position and the running maximum, in quarter steps.
        for s in range(-12, 13):
            for r in range(s, min(s+4, 13)):
                a = min(4, 8*((r+12)//8)-12)
                target = a + 2*max(0, r-a-4)
                if s in (-12, -4, 4, 12):
                    self.assertEqual(target, s)
                for lo in (-12, -4, 4):
                    if lo < s < lo+8:
                        self.assertTrue(lo <= target <= lo+8)


if __name__ == '__main__':
    unittest.main()
