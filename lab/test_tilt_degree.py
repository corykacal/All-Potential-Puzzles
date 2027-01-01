"""Known-start tilt routes of degree three, and the optional five-tilt variant."""
from collections import defaultdict, deque
from itertools import count, permutations
from math import isqrt
from random import Random
import unittest

if __package__:
    from .test_tilt_gap import labels, first_returns
    from .tilt_depth import shift
else:
    from test_tilt_gap import labels, first_returns
    from tilt_depth import shift


def incoming(out):
    inc = [set() for _ in out]
    for i, row in enumerate(out):
        for j in row:
            inc[j].add(i)
    return inc


def graph_without_degree_limit(rows):
    n = len(rows)
    out = [set(row)-{i} for i, row in enumerate(rows)]
    if not n or any(j not in range(n) for row in out for j in row):
        raise ValueError("Expected vertices numbered 0..n-1")
    inc = incoming(out)
    return out, inc, [a | b | {i} for i, (a, b) in enumerate(zip(out, inc))]


def graph(rows, five=False):
    out, inc, near = graph_without_degree_limit(rows)
    if max(map(len, out)) > (4 if five else 3) or (not five and max(map(len, inc)) > 3):
        raise ValueError("Degree bound exceeded")
    return out, inc, near


def matching(out, inc):
    """Complete to a cubic bipartite multigraph and keep one matching."""
    left = [i for i, row in enumerate(out) for _ in range(3-len(row))]
    right = [i for i, row in enumerate(inc) for _ in range(3-len(row))]
    padded = [set(row) for row in out]
    for i, j in zip(left, right, strict=True):
        padded[i].add(j)  # parallel copies irrelevant to the matching
    mate, prev = {}, {}
    for root in range(len(out)):
        queue, seen = deque([root]), {}
        while queue:
            i = queue.popleft()
            for j in sorted(padded[i]):
                if j in seen:
                    continue
                seen[j] = i
                if j in prev:
                    queue.append(prev[j])
                else:
                    while True:
                        i = seen[j]
                        back = mate.get(i)
                        mate[i], prev[j] = j, i
                        if back is None:
                            break
                        j = back
                    queue.clear()
                    break
        if root not in mate:
            raise AssertionError("no augmenting path")
    return [{mate[i]} & row for i, row in enumerate(out)]


def layers(red):
    """Greedy centers and distances to the nearest one, in the initial graph."""
    near = [a | b for a, b in zip(red, incoming(red))]
    dist = [5]*len(red)
    for i in range(len(red)):
        if dist[i] < 5:
            continue
        dist[i] = 0
        todo = deque([i])
        while todo:
            j = todo.popleft()
            for k in near[j]:
                if dist[j]+1 < dist[k]:
                    dist[k] = dist[j]+1
                    todo.append(k)
    return near, dist


def recolor(out, original):
    blue = [set(b) for b in original]
    red = [row-b for row, b in zip(out, blue)]
    near, dist = layers(red)
    inc, pred = incoming(red), incoming(original)
    x = [0]*len(out)
    for j, d in enumerate(dist):
        if d or len(inc[j]) < 2:
            continue
        i = next(i for i in sorted(inc[j]) if not original[i] & pred[j])
        red[i].remove(j)
        blue[i].add(j)
        if i in red[j]:
            x[i], x[j] = -1, 1
            for k in original[i] & inc[i]:
                x[k] = -2
            for t in pred[j] & red[j]:
                x[t] = 2
    return red, blue, x, near, dist


def heights(out, near, starts):
    """Each starts entry is absent (-1) or a layer's first round."""
    rounds = {}
    for i, base in enumerate(starts):
        if base < 0:
            continue
        forbidden = {rounds[j] for j in near[i] if j in rounds}
        rounds[i] = next(r for r in count(base) if r not in forbidden)
    inc, signs = incoming(out), {}
    for i in sorted(rounds, key=rounds.get):
        earlier = inc[i] & signs.keys()
        if len(earlier) > 1:
            earlier = out[i] & signs.keys()
        assert len(earlier) <= 1
        signs[i] = -signs[next(iter(earlier))] if earlier else 1
    before = {i: {j for j in inc[i] if signs.get(j) == s} for i, s in signs.items()}
    todo = deque(i for i, q in before.items() if not q)
    z = [0]*len(out)
    while todo:
        i = todo.popleft()
        z[i] = signs[i]*(1+max((abs(z[j]) for j in inc[i]
                                if signs.get(j) == signs[i]), default=0))
        for j in out[i]:
            if signs.get(j) == signs[i]:
                before[j].remove(i)
                if not before[j]:
                    todo.append(j)
    assert all(z[i] for i in signs)
    return z


def refine(values, blocks):
    result = [[] for _ in values]
    for column, block in zip(zip(*values), blocks, strict=True):
        keys = list(zip(block, column))
        rank = {k: 4*i for i, k in enumerate(sorted(set(keys)), 1)}
        for row, k in zip(result, keys):
            row.append(rank[k])
    return list(map(tuple, result))


def layout(rows):
    out, inc, near = graph(rows)
    red, blue, x, rn, dist = recolor(out, matching(out, inc))
    y = heights(red, rn, [4*(4-d) for d in dist])
    bn = [a | b for a, b in zip(blue, incoming(blue))]
    z = heights(blue, bn, [0 if d == 0 else -1 for d in dist])
    assert max(map(abs, y)) <= 33 and max(map(abs, z)) <= 5
    pads = refine(labels(near), (x, y, z))
    last = {(i, j): (1 if j in red[i] else 2)
            for i, row in enumerate(out) for j in row}
    arms = defaultdict(list)
    for i in range(len(out)):
        for axis, row in ((1, red[i]), (2, blue[i])):
            split = {j: (1 if pads[i][0] < pads[j][0] else -1)
                     for j in row if last.get((j, i), axis) != axis}
            assert len(row) <= 2 and len(set(split.values())) == len(split)
            spare = iter(s for s in (1, -1) if s not in split.values())
            for j in sorted(row):
                sign = split[j] if j in split else next(spare)
                arms[i, sign].append((j, axis))
        for axis in (1, 2):
            assert len({pads[j][axis] < pads[i][axis] for j in inc[i]
                        if last[j, i] == axis}) <= 1
    return pads, arms


def compile_degree(rows, five=False):
    """Return the open cell set, pads and the direct word of every arc."""
    if five:
        out, _, near = graph(rows, True)
        pads = [tuple(4*x for x in row) for row in labels(near)]
        arms = defaultdict(list)
        for i, row in enumerate(out):
            for r, j in enumerate(sorted(row)):
                arms[i, 1 if r < 2 else -1].append((j, 1+r % 2))
    else:
        pads, arms = layout(rows)

    free, words = set(pads), {}
    used, load = defaultdict(set), defaultdict(int)
    k = isqrt(len(rows)-1)+1
    upper = [max(column) for column in zip(*pads)]

    def draw(start, axis, finish, cap=True):
        move = (axis+1)*(1 if start[axis] < finish else -1)
        if cap:
            free.add(shift(start, -move))
        p = start
        while p[axis] != finish:
            p = shift(p, move)
            free.add(p)
        return p, move

    def choose(keys, start, sign=0):
        blocked = set().union(*(used[key] for key in keys), used[sign])
        r = next(h for h in count(start) if h not in blocked)
        for key in keys:
            used[key].add(r)
        if sign:
            load[sign, r] += 1
            if load[sign, r] == k:
                used[sign].add(r)
        return r

    for i, p in enumerate(pads):
        for s in (-1, 1):
            block = arms[i, s]
            keys = {(s, a, pads[b][a]) for a in (1, 2)
                    for b in [i]+[j for j, _ in block]}
            h = choose(keys, 2, s) if block else 1
            outside = (upper[0] if s > 0 else 0)+s*4*h
            bend, first = draw(p, 0, outside, False)
            for j, final in block:
                q, other = pads[j], 3-final
                if five:
                    extra = choose({('arm', final, outside), ('target', final, q[0]),
                                    ('row', final, p[other]), ('row', final, q[other])}, 1)
                    legs = [(final, upper[final]+4*extra), (0, q[0]),
                            (other, q[other]), (final, q[final])]
                else:
                    legs = [(other, q[other]), (0, q[0]), (final, q[final])]
                t, word = bend, [first]
                for axis, value in legs:
                    t, move = draw(t, axis, value)
                    word.append(move)
                assert t == q
                words[i, j] = tuple(word)
    free.update((upper[0]+2, y, z) for y in range(4, upper[1]+1)
                for z in range(4, upper[2]+1))
    return free, pads, words


def expanded(rows, a, b):
    """Truncate both tries before their last digits and join by original arc."""
    out, inc, _ = graph_without_degree_limit(rows)
    result = [set() for _ in out]

    def ends(table, radix, inward):
        depth, capacity = 0, radix
        while capacity < max(map(len, table)):
            capacity *= radix
            depth += 1
        endpoints = {}
        for i, row in enumerate(table):
            local = {(0, 0): i}
            for code, j in enumerate(sorted(row)):
                parent = i
                for d in range(1, depth+1):
                    key = (d, code // radix**(depth+1-d))
                    if key not in local:
                        child = local[key] = len(result)
                        result.append(set())
                        x, y = (child, parent) if inward else (parent, child)
                        result[x].add(y)
                    parent = local[key]
                endpoints[(j, i) if inward else (i, j)] = parent
        return endpoints, depth

    if min(a, b) < 2:
        raise ValueError("arities must be at least two")
    source, r = ends(out, a, False)
    target, s = ends(inc, b, True)
    for arc, i in source.items():
        result[i].add(target[arc])
    return result, r, s


class TiltDegree(unittest.TestCase):
    def audit(self, rows, five=False, flood=False):
        free, pads, words = compile_degree(rows, five)
        self.assertEqual(len(pads), len(set(pads)))
        for i, row in enumerate(rows):
            found = first_returns(free, pads, i)
            self.assertEqual(found, {j: (words[i, j], 1) for j in set(row)-{i}})
            for word, ways in found.values():
                self.assertEqual((len(word), ways), (5 if five else 4, 1))
                self.assertEqual(word[0], -word[2])
        if flood:
            todo = [pads[0]]
            free.remove(pads[0])
            while todo:
                p = todo.pop()
                for a in (-3, -2, -1, 1, 2, 3):
                    q = shift(p, a)
                    if q in free:
                        free.remove(q)
                        todo.append(q)
            self.assertFalse(free)

    def test_small_graphs(self):
        total = 0
        for n in range(1, 5):
            arcs = list(permutations(range(n), 2))
            for mask in range(1 << len(arcs)):
                rows = [[] for _ in range(n)]
                for k, (i, j) in enumerate(arcs):
                    if mask >> k & 1:
                        rows[i].append(j)
                self.audit(rows, flood=n < 4)
                total += 1
        self.assertEqual(total, 4165)

    def test_two_step_exception(self):
        out = [{1, 2}, {0, 2}, {0, 1}, {0}]
        red, blue, *_ = recolor(out, [set(), {2}, {0}, set()])
        # Moving 1->0 would require the X order to wrap around 2,1,0,2.
        self.assertIn(0, blue[3])
        self.assertIn(0, red[1])
        self.audit(out, flood=True)

    def test_two_split_neighbors(self):
        out = [{1, 3}, {0, 2}, {1}, {0}, {0}]
        _, _, x, _, _ = recolor(out, [set(), {2}, set(), {0}, set()])
        self.assertEqual(x, [1, -1, -2, 2, 0])
        self.audit(out, flood=True)

    def test_four_pads(self):
        rows = [set(range(4))-{i} for i in range(4)]
        free, _, words = compile_degree(rows)
        self.assertEqual(len(free), 709)
        self.assertEqual([words[0, j] for j in (1, 2, 3)],
                         [(1, 2, -1, -3), (-1, -3, 1, -2), (1, -3, -1, -2)])
        self.audit(rows, flood=True)

    def test_more(self):
        rng = Random(889)
        for five in (False, True):
            self.audit([[0, 1, 1], [0], [], [4], [], []], five, True)
            for n in (5, 8, 17, 59, 97):
                d = 4 if five else 3
                self.audit([[(i+k) % n for k in range(1, d+1)] for i in range(n)],
                           five, n < 10)
                for _ in range(3):
                    rows = list(zip(*(rng.sample(range(n), n) for _ in range(d))))
                    self.audit(rows, five)
                    self.audit([[j for j in r if rng.randrange(3)] for r in rows], five)
        self.audit([list(range(4)) for _ in range(27)], five=True, flood=True)

    def test_bad_input(self):
        for rows in ([], [[1]], [[1, 2, 3, 4], [], [], [], []], [[], [0], [0], [0], [0]]):
            with self.assertRaises(ValueError):
                compile_degree(rows)
        with self.assertRaises(ValueError):
            compile_degree([[1, 2, 3, 4, 5], [], [], [], [], []], five=True)

    def test_uniform_depth(self):
        for n, a, b in ((8, 3, 3), (11, 4, 6), (14, 3, 3)):
            rows = [{j for j in range(n) if j != i and (i*j) % 5 < 3} for i in range(n)]
            tree, r, s = expanded(rows, a, b)
            self.assertLessEqual(max(map(len, tree)), a)
            self.assertLessEqual(max(map(len, incoming(tree))), b)
            m = sum(map(len, rows))
            self.assertLessEqual(len(tree), n*(1+r+s)+m/(a-1)+m/(b-1))
            free, pads, _ = compile_degree(tree, five=a == 4)
            for i, targets in enumerate(rows):
                hits = first_returns(free, pads[:n], i)
                self.assertEqual(set(hits), targets)
                for word, ways in hits.values():
                    self.assertEqual((len(word), ways), ((4 if a == 3 else 5)*(1+r+s), 1))


if __name__ == "__main__":
    unittest.main()
