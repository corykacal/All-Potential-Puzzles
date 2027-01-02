"""Four full tilts per edge with known start. See research/tilt/tilt_gap.md."""
from collections import Counter, defaultdict, deque
from itertools import count, permutations, product
from math import isqrt
from random import Random
import unittest

if __package__:
    from .tilt_depth import shift, slide
else:
    from tilt_depth import shift, slide


def labels(neighborhoods):
    """Private coordinate pairs for all ordered neighbors and diagonals."""
    k = isqrt(len(neighborhoods)-1)+1
    axes = []
    for _ in range(3):
        current, loads, saturated = [], Counter(), set()
        pairs = [defaultdict(set) for axis in axes]
        for near in neighborhoods:
            avoid = saturated | {current[b] for j in near for b in neighborhoods[j]
                                 if b < len(current)}
            for axis, used in zip(axes, pairs):
                for j in near:
                    avoid.update(used[axis[j]])
            value = next(t for t in count(1) if t not in avoid)
            current.append(value)
            loads[value] += 1
            if loads[value] == k:
                saturated.add(value)
            for axis, used in zip(axes, pairs):
                for j in near:
                    used[axis[j]].add(value)
        axes.append(current)
    # Adjacent vertices compare in the same order on Y and Z.
    groups = []
    for i, near in enumerate(neighborhoods):
        used = {groups[j] for j in near if j < i}
        groups.append(next(c for c in count() if c not in used))
    for axis in (1, 2):
        pairs = list(zip(groups, axes[axis]))
        rank = {p: r for r, p in enumerate(sorted(set(pairs)), 1)}
        axes[axis] = [rank[p] for p in pairs]
    return list(zip(*axes))


def route_axes(out, incoming, coords, signs):
    """Assign the incoming axes, splitting one mixed line per odd cycle."""
    last, seen = {}, set()
    mutual = [a & b for a, b in zip(out, incoming)]
    for start in sorted(range(len(out)), key=lambda i: len(mutual[i])):
        if start in seen:
            continue
        seen.add(start)
        path, i = [], start
        while choices := mutual[i]-seen:
            j = min(choices)
            path.append((i, j))
            seen.add(j)
            i = j
        if len(path) >= 2 and start in mutual[i]:
            path.append((i, start))
            if len(path) % 2:
                for p, (a, b) in enumerate(path):
                    if coords[a][0] > coords[b][0]:
                        a, b = b, a
                    if signs.get((a, b), 1) == 1 and signs.get((b, a), -1) == -1:
                        signs[a, b], signs[b, a] = 1, -1
                        path = path[p+1:]+path[:p]
                        break
                else:
                    raise ValueError("Incompatible first signs on an odd cycle")
        for index, (a, b) in enumerate(path):
            last[a, b] = last[b, a] = 1+index % 2
    for i, row in enumerate(out):
        used = {signs[i, j] for j in row if (i, j) in signs}
        spare = iter(s for s in (1, -1) if s not in used)
        for j in sorted(row):
            if (i, j) not in signs:
                signs[i, j] = next(spare)
    for j, row in enumerate(incoming):
        used = {last[i, j] for i in row if (i, j) in last}
        spare = iter(a for a in (1, 2) if a not in used)
        for i in sorted(row):
            if (i, j) not in last:
                last[i, j] = next(spare)
    return last


def compile_graph(rows, keep_bits=False):
    """Return open cells, pads and words. With keep_bits the two columns permute."""
    n = len(rows)
    if not n or any(j not in range(n) for row in rows for j in row):
        raise ValueError("Expected a nonempty graph on 0..n-1")
    out = [set(row)-{i} for i, row in enumerate(rows)]
    incoming = [set() for _ in out]
    for i, row in enumerate(out):
        for j in row:
            incoming[j].add(i)
    if any(len(row) > 2 for row in out+incoming):
        raise ValueError("Maximum in- and out-degree two")
    signs = {}
    if keep_bits:
        if any(len(r) != 2 for r in rows) or any(len(set(c)) != n for c in zip(*rows)):
            raise ValueError("Expected two permutations")
        for i, row in enumerate(rows):
            for j, s in zip(row, (1, -1)):
                if i != j:
                    signs.setdefault((i, j), s)
    coords = labels([a | b | {i} for i, (a, b) in enumerate(zip(out, incoming))])
    last = route_axes(out, incoming, coords, signs)
    pads = [tuple(4*x for x in pos) for pos in coords]
    xmax = max(p[0] for p in pads)
    free, words = set(), {}
    used = defaultdict(set)

    def draw(p, q, axis, cap):
        a = (axis+1)*(1 if q[axis] > p[axis] else -1)
        if cap:
            free.add(shift(p, -a))
        free.add(p)
        while p != q:
            p = shift(p, a)
            free.add(p)
        return a

    for i, row in enumerate(out):
        p = pads[i]
        for j in sorted(row):
            s, u, q = signs[i, j], last[i, j], pads[j]
            v = 3-u
            keys = {(s, axis, r[axis]) for r in (p, q) for axis in (1, 2)}
            avoid = set().union(*(used[key] for key in keys))
            height = next(t for t in count(2) if t not in avoid)
            for key in keys:
                used[key].add(height)
            h = (xmax if s > 0 else 0)+4*s*height
            a = (h, *p[1:])
            b = tuple(q[t] if t == v else a[t] for t in range(3))
            c = (q[0], *b[1:])
            words[i, j] = (draw(p, a, 0, False), draw(a, b, v, True),
                           draw(b, c, 0, True), draw(c, q, u, True))
        for s in {1, -1}-{signs[i, j] for j in row}:
            draw(p, (xmax+4 if s > 0 else -4, *p[1:]), 0, False)
    # The joining sheet is crossed in flight only.
    free.update((xmax+2, y, z) for y in range(4, max(p[1] for p in pads)+1)
                for z in range(4, max(p[2] for p in pads)+1))
    return free, pads, words


def compile_bipartite(rows, side):
    """Use three tilts if the connected input comes with a bipartition."""
    near = [{i} for i in range(len(rows))]
    sources = [set() for _ in rows]
    for i, row in enumerate(rows):
        for j in row:
            if side[i] == side[j]:
                raise ValueError("Expected arcs between different sides")
            near[i].add(j)
            near[j].add(i)
            sources[j].add(i)
    if any(len(row) > 2 for row in (*rows, *sources)):
        raise ValueError("Maximum in- and out-degree two")
    coords = labels(near)
    span = max(map(max, coords))
    pads = [tuple(4*(x+s*span) for x in p) for p, s in zip(coords, side)]
    routes = {}
    for i, row in enumerate(rows):
        for u, j in enumerate(row):
            routes.setdefault((i, j), (u, 1-u, 2))
    return draw_three(pads, routes)


def draw_three(pads, routes):
    free, words = set(pads), {}
    for (i, j), order in routes.items():
        p, q = pads[i], pads[j]
        word = []
        for axis in order:
            a = (axis+1)*(1 if q[axis] > p[axis] else -1)
            word.append(a)
            if axis != order[0]:
                free.add(shift(p, -a))
            while p[axis] != q[axis]:
                p = shift(p, a)
                free.add(p)
        words[i, j] = tuple(word)
    return free, pads, words


def compile_odd(n):
    """A separate entry axis at pad zero for a bidirected odd cycle."""
    near = [{(i-1) % n, i, (i+1) % n} for i in range(n)]
    coords = labels(near)
    span = max(map(max, coords))
    pads, routes = [], {}
    for i, (x, y, z) in enumerate(coords):
        x += span*(1 if i == 0 else 2 if i == n-1 else 0)
        y += span*(i == 0)
        z += span*(1 if i == 0 else 2 if i % 2 == 0 else 0)
        pads.append((4*x, 4*y, 4*z))
        for j in sorted(near[i]-{i}):
            if j == 0:
                routes[i, j] = (0, 2, 1)
            elif i == 0 or i not in (1, n-1) and i < j:
                routes[i, j] = (0, 1, 2)
            else:
                routes[i, j] = (1, 0, 2)
    return draw_three(pads, routes)


def first_returns(free, pads, source):
    """Explore all settled positions until the next pad, counting shortest words."""
    ids = {p: i for i, p in enumerate(pads)}
    p = pads[source]
    reached, queue = {p: ((), 1)}, deque([p])
    while queue:
        p = queue.popleft()
        history, ways = reached[p]
        for a in (1, -1, 2, -2, 3, -3):
            q = slide(free, p, a)
            if q not in reached:
                reached[q] = history+(a,), ways
                if q not in ids:
                    queue.append(q)
            elif len(reached[q][0]) == len(history)+1:
                reached[q] = reached[q][0], reached[q][1]+ways
    return {j: reached[p] for p, j in ids.items() if j != source and p in reached}


class TiltGap(unittest.TestCase):
    def check_graph(self, rows, keep_bits=False, side=None):
        if side is None:
            free, pads, words = compile_graph(rows, keep_bits)
        else:
            free, pads, words = compile_bipartite(rows, side)
        self.assertEqual(len(set(pads)), len(rows))
        for i, row in enumerate(rows):
            expected = {j: (words[i, j], 1) for j in set(row)-{i}}
            self.assertEqual(first_returns(free, pads, i), expected)
            for j, (word, _) in expected.items():
                if side is not None:
                    correct = ((1, 2, 3), (2, 1, 3))[row.index(j)]
                    self.assertEqual(word, tuple((1-2*side[i])*a for a in correct))
                    continue
                s, a, t, b = word
                self.assertEqual((abs(s), s+t, a*b), (1, 0, 6))
                if keep_bits:
                    self.assertEqual(word[0], 1-2*row.index(j))
        todo = [pads[0]]
        free.remove(pads[0])
        while todo:
            p = todo.pop()
            for a in (1, -1, 2, -2, 3, -3):
                q = shift(p, a)
                if q in free:
                    free.remove(q)
                    todo.append(q)
        self.assertFalse(free)

    def test_small_graphs(self):
        for n in (1, 2, 3):
            arcs = list(permutations(range(n), 2))
            for mask in range(1 << len(arcs)):
                rows = [[] for _ in range(n)]
                for r, (i, j) in enumerate(arcs):
                    if mask & (1 << r):
                        rows[i].append(j)
                self.check_graph(rows)

    def test_permutations(self):
        for n in (1, 2, 3, 4):
            for f, g in product(permutations(range(n)), repeat=2):
                self.check_graph(list(zip(f, g)), True)

    def test_reuse(self):
        rng = Random(6007)
        for n in (5, 17, 64, 121):
            self.check_graph([((i-1) % n, (i+1) % n) for i in range(n)], True)
            f, g = (rng.sample(range(n), n) for _ in range(2))
            self.check_graph(list(zip(f, g)), True)
            self.check_graph([[j for j in r if rng.randrange(3)] for r in zip(f, g)])

    def test_bipartite(self):
        for n in (1, 2, 3, 4, 19, 65):
            f = [(i+1) % n+n for i in range(n)]
            rng = Random(n)
            for g in (f, rng.sample(f, n), list(reversed(f))):
                rows = list(zip(f, g))+[(i, i) for i in range(n)]
                self.check_graph(rows, side=[0]*n+[1]*n)
        with self.assertRaises(ValueError):
            compile_bipartite([(1,), (2,), (0,)], [0, 1, 0])

    def test_odd(self):
        for n in (3, 5, 7, 9, 31, 101):
            free, pads, words = compile_odd(n)
            for i in range(n):
                expected = {j: (words[i, j], 1) for j in ((i-1) % n, (i+1) % n)}
                self.assertEqual(first_returns(free, pads, i), expected)

    def test_reverse_if_caps_missing(self):
        free, pads, words = compile_graph([[1, 2], [], []])
        p = pads[0]
        for k, a in enumerate(words[0, 1]):
            if k:
                free.remove(shift(p, -a))
            p = slide(free, p, a)
        self.assertIn(2, first_returns(free, pads, 1))


if __name__ == "__main__":
    unittest.main()
