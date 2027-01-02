"""Construct the three-tilt boards of research/tilt/tilt_three.md and audit their cells."""
from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random
import unittest

if __package__:
    from .test_tilt_gap import draw_three, first_returns, labels
    from .tilt_depth import shift, slide
else:
    from test_tilt_gap import draw_three, first_returns, labels
    from tilt_depth import shift, slide


def graph(rows):
    n = len(rows)
    if not n or any(j not in range(n) for row in rows for j in row):
        raise ValueError("Expected vertices numbered 0..n-1")
    out = [set(row)-{i} for i, row in enumerate(rows)]
    inc = [set() for _ in out]
    for i, row in enumerate(out):
        for j in row:
            inc[j].add(i)
    if any(len(row) > 2 for row in out+inc):
        raise ValueError("Expected maximum indegree and outdegree two")
    near = [a | b | {i} for i, (a, b) in enumerate(zip(out, inc))]
    return out, inc, near


def groups(out, inc, near):
    """Return a center set and signed heights, zero precisely on the centers."""
    centers, covered = set(), set()
    for i, row in enumerate(near):
        if i not in covered:
            centers.add(i)
            covered.update(j for a in row for j in near[a])
    # Four independent rounds at each positive distance, farthest first.
    rounds = {}
    for i, row in enumerate(near):
        if i not in centers:
            start = 4 if row & centers else 0
            occupied = {rounds[j] for j in row if j in rounds}
            rounds[i] = next(r for r in range(start, start+4) if r not in occupied)
    signs = {}
    for i in sorted(rounds, key=rounds.get):
        earlier = inc[i] & signs.keys()
        if len(earlier) == 2:
            earlier = out[i] & signs.keys()
        assert len(earlier) <= 1
        signs[i] = -signs[next(iter(earlier))] if earlier else 1
    # Longest monochromatic directed path ending at each noncenter.
    missing = {i: sum(signs.get(j) == s for j in inc[i]) for i, s in signs.items()}
    queue = deque(i for i, d in missing.items() if not d)
    height = [0]*len(out)
    while queue:
        i = queue.popleft()
        s = signs[i]
        height[i] = s*(1+max((abs(height[j]) for j in inc[i]
                              if signs.get(j) == s), default=0))
        for j in out[i]:
            if signs.get(j) == s:
                missing[j] -= 1
                if not missing[j]:
                    queue.append(j)
    assert all(1 <= abs(height[i]) <= 15 for i in signs)
    return centers, height


def refine(group, values):
    keys = list(zip(group, values))
    ranks = {p: 12*i for i, p in enumerate(sorted(set(keys)), 1)}
    return [ranks[p] for p in keys]


def compile_three(rows):
    """Return a connected open cell set, marked pads and the shortest word per arc."""
    out, inc, near = graph(rows)
    centers, height = groups(out, inc, near)
    xgroup, ygroup, routes = [0]*len(rows), [0]*len(rows), {}
    for i, row in enumerate(out):
        if i in centers:
            ygroup[i] = 1
            for sign, j in zip((-1, 1), sorted(row)):
                xgroup[j] = sign
                routes[i, j] = (0, 1, 2)
        else:
            for u, j in enumerate(sorted(row, key=lambda j: (j not in centers, j))):
                routes[i, j] = (0, 2, 1) if j in centers else (u, 1-u, 2)
    x, y, z = zip(*labels(near))
    pads = list(zip(refine(xgroup, x), refine(ygroup, y), refine(height, z)))
    free, pads, words = draw_three(pads, routes)
    # Join one X run per source to a spine below the board. Isolated
    # vertices receive their own half-pitch blind run first.
    for i, row in enumerate(out):
        x, y, z = pads[i]
        if row:
            j = min(row)
            if routes[i, j][0] == 1:
                y = pads[j][1]
            x += 3 if pads[j][0] > x else -3
        elif not inc[i]:
            free.update((x+d, y, z) for d in range(1, 7))
            x += 3
        else:
            continue
        free.update((x, y, h) for h in range(z+1))
        free.update((x, h, 0) for h in range(y+1))
        free.update((h, 0, 0) for h in range(x+1))
    return free, pads, words


def small_graphs(n):
    arcs = list(permutations(range(n), 2))
    for mask in range(1 << len(arcs)):
        rows = [[] for _ in range(n)]
        incoming = [0]*n
        for bit, (i, j) in enumerate(arcs):
            if mask & (1 << bit):
                rows[i].append(j)
                incoming[j] += 1
                if incoming[j] > 2 or len(rows[i]) > 2:
                    break
        else:
            yield rows


def partitions(prefix=()):
    """Equality patterns of five values, in order of first occurrence."""
    if len(prefix) == 5:
        yield prefix
    else:
        for v in range(max(prefix, default=-1)+2):
            yield from partitions((*prefix, v))


def forced_moves(pads, routes, orders):
    """Per axis and class ordering, compute endpoints forced on overlapping runs."""
    runs = [[], [], []]
    points = set(pads)
    for (i, j), seq in routes.items():
        p = pads[i]
        for a in seq:
            q = p[:a]+(pads[j][a],)+p[a+1:]
            points.add(q)
            runs[a].append((p, q))
            p = q
    options = []
    for axis, segments in enumerate(runs):
        def key(p):
            return p[:axis]+p[axis+1:]

        axes_moves = set()
        for rank in orders[axis]:
            def pos(p):
                return rank[p[axis]]

            intervals = [(key(p), min(pos(p), pos(q)), max(pos(p), pos(q)))
                         for p, q in segments]
            # No required leg may have an open continuation beyond its end.
            if any(key(q) == line and (lo <= pos(q) < hi if pos(p) < pos(q)
                                       else lo < pos(q) <= hi)
                   for p, q in segments for line, lo, hi in intervals):
                continue
            merged = []
            for line, lo, hi in sorted(intervals):
                if merged and line == merged[-1][0] and lo <= merged[-1][2]:
                    _, lo, end = merged.pop()
                    hi = max(end, hi)
                merged.append((line, lo, hi))
            moves = set()
            for line, lo, hi in merged:
                members = {u for u in points if key(u) == line and lo <= pos(u) <= hi}
                exits = {q for p, q in segments if p in members}
                moves.update(product(members, exits))
            axes_moves.add(frozenset(moves))
        if not axes_moves:
            return []
        options.append(axes_moves)
    return options


def two_tilt_obstruction(deadline=False):
    """Necessary conditions only. Zero survivors excludes all grid sizes."""
    vertices = range(5)
    axes = range(3)
    arcs = [(i, (i+d) % 5) for i in vertices for d in (1, 2)]
    triples = [(i, j, k) for i, j in arcs for v, k in arcs
               if j == v and (i, k) not in arcs]
    counts = Counter()

    def ordered(axis, column, routes):
        # Only comparisons on this one axis are needed.
        for rank in permutations(range(max(column)+1)):
            x = [rank[c] for c in column]
            for i in vertices:
                a, b = (i-1) % 5, (i-2) % 5
                if routes[a, i][-1] == routes[b, i][-1] == axis:
                    if (x[a]-x[i])*(x[b]-x[i]) < 0:
                        break  # A pad cannot be approached from both sides.
                a, b = (i+1) % 5, (i+2) % 5
                if routes[i, a][0] == routes[i, b][0] == axis:
                    if x[a] != x[b] and (x[a]-x[i])*(x[b]-x[i]) > 0:
                        break  # One signed launch cannot have two endpoints.
            else:
                yield rank

    for cols in combinations_with_replacement(partitions(), 3):
        pads = list(zip(*cols))
        if len(set(pads)) != 5:
            continue
        if any(max(Counter(zip(a, b)).values()) > 2 for a, b in combinations(cols, 2)):
            continue  # Three collinear pads would force a reciprocal pair.
        choices = []
        for i, j in arcs:
            diff = [a for a in axes if pads[i][a] != pads[j][a]]
            if len(diff) > 2:
                break
            options = []
            for seq in permutations(diff):
                bend = list(pads[i])
                bend[seq[0]] = pads[j][seq[0]]
                direct = len(seq) == 1 or tuple(bend) not in pads
                if not direct:
                    k = pads.index(tuple(bend))
                    if (i, k) not in arcs or (k, j) not in arcs:
                        continue
                options.append((seq, direct))
            choices.append(options)
        else:
            counts["layouts"] += 1
            for selection in product(*choices):
                routes = {e: r for e, (r, _) in zip(arcs, selection)}
                direct = {e for e, (_, clear) in zip(arcs, selection) if clear}
                # A two-leg route is allowed to stop at an intervening pad.
                def excluded(i, j, k):
                    if deadline:
                        return len(routes[i, j])+len(routes[j, k]) <= 3
                    return (i, j) in direct and (j, k) in direct

                if any(excluded(i, j, k) and routes[i, j][-1] == routes[j, k][0]
                       for i, j, k in triples):
                    continue
                counts["axis choices"] += 1
                orders = [list(ordered(a, cols[a], routes)) for a in axes]
                if not all(orders):
                    continue
                if not deadline:
                    counts["survivors"] += 1
                    continue
                counts["signs"] += 1
                options = forced_moves(pads, routes, orders)
                if not options:
                    continue
                counts["runs"] += 1
                for choice in product(*options):
                    moves = {(p, p) for p in pads}.union(*choice)
                    if not any(u == v and p in pads and q in pads and
                               (pads.index(q), pads.index(p)) in arcs
                               for p, u in moves for v, q in moves):
                        counts["survivors"] += 1
                        break
    return counts


class TiltThree(unittest.TestCase):
    def audit(self, rows, flood=False):
        free, pads, words = compile_three(rows)
        self.assertEqual(len(set(pads)), len(rows))
        for i, row in enumerate(rows):
            expected = {j: (words[i, j], 1) for j in set(row)-{i}}
            self.assertEqual(first_returns(free, pads, i), expected, (rows, i))
            for word, _ in expected.values():
                self.assertEqual(sorted(map(abs, word)), [1, 2, 3])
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

    def test_exhaustive(self):
        for n in range(1, 5):
            for rows in small_graphs(n):
                self.audit(rows, n < 4)

    def test_connected_cells(self):
        self.audit([[], [], [], [], []], True)
        self.audit([[1, 2], [0, 2], [1, 0], [4], [3], [], [7, 8], [], []], True)
        self.audit([[1, 1], [1, 0], [3], [2], [4]], True)

    def test_larger(self):
        rng = Random(711)
        for n in (5, 7, 16, 33, 81, 127):
            self.audit([[(i-1) % n, (i+1) % n] for i in range(n)])
            for _ in range(2):
                f, g = (rng.sample(range(n), n) for _ in range(2))
                self.audit(list(zip(f, g)))
                self.audit([[j for j in row if rng.randrange(3)] for row in zip(f, g)])

    def test_bad_input(self):
        for rows in ([], [[1]], [[1, 2, 3], [], [], []], [[], [0], [0], [0]]):
            with self.assertRaises(ValueError):
                compile_three(rows)

    def test_missing_caps(self):
        free, pads, words = compile_three([[1, 2], [], []])
        p = pads[0]
        for k, a in enumerate(words[0, 1]):
            if k:
                free.remove(shift(p, -a))
            p = slide(free, p, a)
        self.assertIn(2, first_returns(free, pads, 1))

    def test_no_two_tilts(self):
        self.assertEqual(two_tilt_obstruction(),
                         {"layouts": 281, "axis choices": 7})
        self.assertEqual(two_tilt_obstruction(deadline=True),
                         {"layouts": 281, "axis choices": 2929, "signs": 1882, "runs": 20})

    def test_five_pad_witness(self):
        rows = [[(i+1) % 5, (i+2) % 5] for i in range(5)]
        self.assertEqual(groups(*graph(rows)), ({0}, [0, 1, -1, 2, -2]))
        free, _, words = compile_three(rows)
        self.assertEqual(len(free), 1080)
        self.assertEqual((words[0, 1], words[0, 2]), ((-1, -2, 3), (1, -2, -3)))
        self.audit(rows, True)


if __name__ == "__main__":
    unittest.main()
