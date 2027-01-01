"""Three-leg tilt layouts and the cost of a common arrival axis."""
from collections import Counter, defaultdict, deque
from itertools import count, product
from math import isqrt
from random import Random
import unittest

if __package__:
    from .test_tilt_degree import graph
    from .test_tilt_gap import first_returns, labels
    from .tilt_depth import shift
else:
    from test_tilt_degree import graph
    from test_tilt_gap import first_returns, labels
    from tilt_depth import shift


def height(out, inc, signs):
    if len(signs) != len(out) or not set(signs) <= {-1, 1}:
        raise ValueError("Supply a sign for every pad")
    left = [sum(signs[i] == signs[j] for i in row) for j, row in enumerate(inc)]
    queue = deque(j for j, d in enumerate(left) if not d)
    h = [1]*len(out)
    while queue:
        i = queue.popleft()
        for j in out[i]:
            if signs[i] == signs[j]:
                h[j] = max(h[j], h[i]+1)
                left[j] -= 1
                if not left[j]:
                    queue.append(j)
    if any(left):
        raise ValueError("Monochromatic cycle")
    return [a*b for a, b in zip(h, signs)]


def sweeps(out, near):
    groups, launch = [], {}
    rounds = []
    for row in near:
        avoid = {rounds[j] for i in row for j in near[i] if j < len(rounds)}
        rounds.append(next(t for t in count() if t not in avoid))
    for u in range(2):
        rank = [0]*len(out)
        for t in range(max(rounds)+1):
            r = max(rounds)-t if u else t
            for i, row in enumerate(out):
                if rounds[i] != r:
                    continue
                pair = sorted(j for j in row if rank[j])[:2]
                value = 0
                if len(row) == 3 and len(pair) == 2:
                    value = min(rank[j] for j in pair)
                    for j in row:
                        launch[i, j] = u if j in pair else 1-u
                if len(row) < 3:
                    for a, j in enumerate(sorted(row)):
                        launch[i, j] = a
                rank[i] = value + (1 << (max(rounds)-t))
        groups.append(rank)
    return groups, launch


def coords(near, groups):
    """Assign Z, X, Y in that order. Separate groups by disjoint intervals."""
    axes = []
    k = isqrt(len(near)-1)+1
    for group in groups:
        axis, loads, saturated = {}, Counter(), set()
        pairs = [defaultdict(set) for _ in axes]
        start, end, last = 1, 0, None
        for i in sorted(range(len(near)), key=group.__getitem__):
            if last != group[i]:
                last, start = group[i], end+1
            avoid = saturated | {axis[j] for b in near[i] for j in near[b] if j in axis}
            for old, used in zip(axes, pairs):
                for j in near[i]:
                    avoid.update(used[old[j]])
            v = next(t for t in count(start) if t not in avoid)
            axis[i] = v
            end = max(end, v)
            loads[v] += 1
            if loads[v] == k:
                saturated.add(v)
            for old, used in zip(axes, pairs):
                for j in near[i]:
                    used[old[j]].add(v)
        axes.append(axis)
    return [tuple(axis[i] for axis in (axes[1], axes[2], axes[0]))
            for i in range(len(near))]


def draw(points, routes, reversible=(), connect=True):
    pitch = 12 if connect else 4
    pads = [tuple(pitch*a for a in pos) for pos in points]
    cells, words, attached = set(pads), {}, set()

    def line(p, a, finish):
        u = abs(a)-1
        while p[u] != finish:
            p = shift(p, a)
            cells.add(p)
        return p

    def join(p):
        p = line(p, -3, 0)
        p = line(p, -2, 0)
        line(p, -1, 0)

    touched = set()
    for (i, j), axes in routes.items():
        p, q = pads[i], pads[j]
        touched.update((i, j))
        word = []
        for u in axes:
            a = (u+1)*(1 if q[u] > p[u] else -1)
            if word and (i, j) not in reversible:
                cells.add(shift(p, -a))
            if connect and not u and i not in attached:
                join(shift(shift(shift(p, a), a), a))
                attached.add(i)
            word.append(a)
            p = line(p, a, q[u])
        words[i, j] = tuple(word)
    for i in set(range(len(pads)))-touched:
        x, y, z = pads[i]
        line(pads[i], 1, x+6)
        join((x+3, y, z))
    return cells, pads, words


def fixed(rows, signs):
    out, inc, near = graph(rows)
    z = height(out, inc, signs)
    groups, launch = sweeps(out, near)
    points = coords(near, [z]+groups)
    return draw(points, {e: (u, 1-u, 2) for e, u in launch.items()})


def subcubic(rows):
    out, _, near = graph(rows)
    if max(map(len, near)) > 4:
        raise ValueError("More than three distinct neighbors")
    # Color incidences by swapping along one alternating path.
    used = defaultdict(dict)
    for i, row in enumerate(near):
        for j in sorted(row-{i}):
            e = min(i, j), max(i, j)
            a = min({0, 1, 2}-used[i].keys())
            b = min({0, 1, 2}-used[e].keys())
            p, path, c = i, [], b
            while c in used[p]:
                q = used[p][c]
                path.append((p, q, c))
                p, c = q, a+b-c
            for p, q, c in path:
                del used[p][c], used[q][c]
            for p, q, c in path:
                used[p][a+b-c] = q
                used[q][a+b-c] = p
            used[i][b] = e
            used[e][b] = i
    launch = {(i, sum(e)-i): a for i in range(len(out)) for a, e in used[i].items()}
    routes = {(i, j): (a, 3-a-launch[j, i], launch[j, i])
              for (i, j), a in launch.items() if j in out[i]}
    return draw(labels(near), routes, {(i, j) for i, j in routes if i in out[j]})


def ladder(m):
    rows = [{i ^ 1} for i in range(2*m)]
    for i in range(0, 2*m-2, 2):
        rows[i].add(i+2)
        rows[i+1].update((i+2, i+3))
        rows[i+2].add(i+1)
    return rows


def strip(rows):
    points, routes, reversible = [], {}, set()
    for v, row in enumerate(rows):
        i, lane = divmod(v, 2)
        s = (-1)**i
        a, b = (s, -2*s)[::1-2*lane]
        t = 1+2*(i % 16)+lane
        points.append(((a+2)*32+t, (b+2)*32+t, 10+4*i+5*s+lane))
        for w in row:
            if w == (v ^ 1):
                routes[v, w] = (1-lane, 2, lane)
                reversible.add((v, w))
            else:
                routes[v, w] = (lane, 1-lane, 2)
    return draw(points, routes, reversible, False)


class Sharp(unittest.TestCase):
    def check(self, rows, result):
        cells, pads, words = result
        self.assertEqual(len(set(pads)), len(rows))
        for i, row in enumerate(rows):
            self.assertEqual(first_returns(cells, pads, i),
                             {j: (words[i, j], 1) for j in set(row)-{i}})
        todo = [pads[0]]
        cells.remove(pads[0])
        while todo:
            p = todo.pop()
            for a in (1, -1, 2, -2, 3, -3):
                q = shift(p, a)
                if q in cells:
                    cells.remove(q)
                    todo.append(q)
        self.assertFalse(cells)

    def test_fixed(self):
        rng = Random(109)
        for n in (1, 4, 7, 23, 89):
            for _ in range(3):
                signs = rng.choices((-1, 1), k=n)
                perms = [rng.sample(range(n), n) for _ in range(3)]
                rows = [{j for j in r if i < j or signs[i] != signs[j]}
                        for i, r in enumerate(zip(*perms))]
                self.check(rows, fixed(rows, signs))

    def test_subcubic(self):
        rng = Random(63)
        for n in (1, 3, 4, 17, 80):
            rows = [{(i-1) % n, (i+1) % n} for i in range(n)]
            order = rng.sample(range(n), n) if n != 4 else [0, 2, 1, 3]
            for i, j in zip(order[::2], order[1::2]):
                rows[i].add(j)
                rows[j].add(i)
            self.check(rows, subcubic(rows))
            partial = [{j for j in row if rng.randrange(3)} for row in rows]
            self.check(partial, subcubic(partial))

    def test_ladder(self):
        for m in (3, 8, 23, 35):
            rows = ladder(m)
            out, inc, _ = graph(rows)
            for j in range(2, 2*m-2):
                for k in out[j]:
                    self.assertTrue(any(i != k and k not in out[i] for i in inc[j]))
            self.check(rows, strip(rows))
            if m < 30:
                self.check(rows, fixed(rows, [1, -1]*m))

    def test_paley(self):
        rows = [{(i+d) % 7 for d in (1, 2, 4)} for i in range(7)]
        out, inc, _ = graph(rows)
        for signs in product((-1, 1), repeat=7):
            with self.assertRaises(ValueError):
                height(out, inc, signs)
            same = [sum(signs[j] == signs[i] for j in row) for i, row in enumerate(out)]
            if len(set(signs)) == 2 and min(same):
                self.assertEqual(sorted(same), [1]*6+[3])
        coords = ((4, 6, 0, 2, 5, 1, 3), (5, 2, 4, 1, 6, 0, 3), (2, 4, 5, 6, 1, 3, 0))
        points = [tuple(a+1 for a in p) for p in zip(*coords)]
        ends = (0, 1, 0, 1, 1, 1, 2)
        starts = ('212', '202', '221', '200', '020', '220', '100')
        routes = {(i, j): (a, 3-a-ends[j], ends[j]) for i, row in enumerate(out)
                  for j, a in zip(sorted(row), map(int, starts[i]))}
        self.check(rows, draw(points, routes))


if __name__ == "__main__":
    unittest.main()
