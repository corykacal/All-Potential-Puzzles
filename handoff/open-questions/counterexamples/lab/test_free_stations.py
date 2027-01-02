"""Sixteen bars that are every puzzle when each puzzle may choose its own stations.

The checker builds the machine of the section "Stations chosen for each puzzle" from pair
contacts alone, lists all legal poses, names them by the recipe and tests that
  * every station and every corridor is connected, stations never touch each other,
  * each corridor touches exactly the two stations of its move,
  * the number of pieces and of independent loops of the filled complex equals that of the puzzle.
Then it evaluates the number of places for large n.

    python -B lab/test_free_stations.py
"""
import itertools, math, random
from collections import deque


def maze_length(c, h):
    """steps from column c to column 2c in the winding track (even columns full)"""
    return c + (c // 2 - 1) * (h - 1)


def isqrt_up(x):
    r = math.isqrt(x)
    return r + (r * r < x)


def cube_up(x):
    q = 0
    while q ** 3 < x:
        q += 1
    return q


def shape(n):
    """c, h of the long track, A, H of the tour track, q for codes, w for copies"""
    best = None
    for p in range(1, 2 * isqrt_up(n) + 3):
        c = 2 * p
        h = 1
        while maze_length(c, h) < 2 * n - 2 and h < 4 * n:
            if p == 1:
                break
            h += 1
        if maze_length(c, h) >= 2 * n - 2 and (best is None or max(2 * c + 1, h) < max(2 * best[0] + 1, best[1])):
            best = (c, h)
    need = 4 * n - 3
    A = 1
    while (A + 1) // 2 * A + (A - 1) // 2 < need:
        A += 2
    q = max(1, cube_up((n - 1) * (n - 2) // 2))
    return best + (A, A, q, isqrt_up(n))


def winding(a, b, h):
    return a % 2 == 0 or b == (h - 1 if a % 4 == 1 else 0)


def components(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    left, out = set(range(n)), []
    while left:
        s = min(left)
        seen, todo = {s}, [s]
        while todo:
            for y in adj[todo.pop()]:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        left -= seen
        out.append((sorted(seen), [e for e in edges if e[0] in seen]))
    return out


class Machine:
    def __init__(self, n, edges):
        self.n, self.edges = n, edges
        c, h, A, H, q, w = self.s = shape(n)
        classes = {}
        for vs, es in components(n, edges):
            classes.setdefault(len(es) - len(vs) + 1, []).append((vs, es))
        entries, self.part = [], {}          # one entry of bar y1: rank, box for y2, y3
        for r, comps in sorted(classes.items()):
            a, b = divmod(len(comps), w)
            it = iter(comps)
            for box in ((a, w), (1, b)):
                if box[0] * box[1]:
                    k = len(entries)
                    entries.append((r, box))
                    for i in range(box[0]):
                        for j in range(box[1]):
                            self.part[k, i, j] = Part(*next(it), q)
        self.entries = entries
        # bars: y1 y2 y3 | six code bars | three z | long track a b | tour track s t
        self.group = [0, 0, 0, 1, 1, 2]
        self.sizes = [2 * len(entries) - 1, 2 * w - 1, 2 * w - 1] + [2 * q + 1] * 6 + [3] * 3 + [2 * c + 1, h, A, H]

    def box(self, k):
        """largest place of each code bar for entry k"""
        q = self.s[4]
        r = self.entries[k][0]
        a1, rest = divmod(r, q * q)
        a2, a3 = divmod(rest, q)
        if a1 > q:
            raise ValueError
        return [2 * x for x in (a1, q, q, a2, q, a3)]

    def ok(self, i, x, j, y):
        """contact of bar i at x with bar j at y, i < j"""
        c, h, A, H, q, w = self.s
        for b, p in ((i, x), (j, y)):
            if b < 3 and p % 2:
                return False                                    # closed places of y
        if i == 0 and j in (1, 2):
            return y // 2 < self.entries[x // 2][1][j - 1]
        if i == 0 and 3 <= j < 9:
            return y <= self.box(x // 2)[j - 3]
        if 3 <= i < 9 and 3 <= j < 9:
            return self.group[i - 3] == self.group[j - 3] or x == 0 or y == 0
        if 3 <= i < 9 and 9 <= j < 12:
            return y == 0 or self.group[i - 3] != j - 9 or (x % 2 == 0 and x >= 2)
        if 3 <= i < 9 and j == 12:
            return y == c or x % 2 == 0
        if 9 <= i < 12 and 9 <= j < 12:
            return x == 0 or y == 0
        if 9 <= i < 12 and j == 12:
            return x != 1 or y in (0, 2 * c)
        if (i, j) == (12, 13):
            return winding(x, y, h)
        if (i, j) == (14, 15):
            return winding(x, y, H)
        return True

    def name(self, p):
        """state ('v', i) or move ('e', i, j) shown by a legal pose"""
        c, h, A, H, q, w = self.s
        part = self.part[tuple(x // 2 for x in p[:3])]
        code = p[3:9]
        move = part.moves.get(code)
        if any(p[9:12]):
            return ('e',) + move
        s, t = p[14], p[15]                                     # place on the tour
        k = s // 2 * (H + 1) + (0 if s % 2 == 0 else H)
        if s % 2 == 0:
            k += t if s % 4 == 0 else H - 1 - t
        goal = part.tour[min(k, len(part.tour) - 1)]
        a, b = p[12], p[13]
        if a == c:
            return goal
        end = part.root if move is None else ('v', move[1] if a > c else move[0])
        d = self.to_end(a, b)
        way = part.way(end, goal)
        return way[min(d, len(way) - 1)]

    def to_end(self, a, b):
        """steps to the end column on the own side of the hub, by search in the track"""
        if not hasattr(self, 'ends'):
            c, h = self.s[:2]
            self.ends = {(x, y): 0 for x in (0, 2 * c) for y in range(h)}
            todo = deque(self.ends)
            while todo:
                x, y = todo.popleft()
                for u, v in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
                    if 0 <= u <= 2 * c and u != c and 0 <= v < h and winding(u, v, h) and (u, v) not in self.ends:
                        self.ends[u, v] = self.ends[x, y] + 1
                        todo.append((u, v))
        return self.ends[a, b]


class Part:
    """one connected piece of the puzzle: a tree with a closed tour, and codes for the other moves"""

    def __init__(self, vs, es, q):
        self.root = ('v', vs[0])
        nb = {v: [] for v in vs}
        for a, b in es:
            nb[a].append((b, (a, b)))
            nb[b].append((a, (a, b)))
        self.tree = {('v', v): [] for v in vs}
        seen, used, self.tour = {vs[0]}, set(), [self.root]

        def go(v):
            for u, e in nb[v]:
                if u not in seen:
                    seen.add(u)
                    used.add(e)
                    m = ('e',) + e
                    self.tree[m] = [('v', v), ('v', u)]
                    self.tree['v', v].append(m)
                    self.tree['v', u].append(m)
                    self.tour += [m, ('v', u)]
                    go(u)
                    self.tour += [m, ('v', v)]
        go(vs[0])
        rest = [e for e in es if e not in used]
        r = len(rest)
        a1, x = divmod(r, q * q)
        a2, a3 = divmod(x, q)
        R = range(1, q + 1)
        codes = [(i, j, k, 0, 0, 0) for i in range(1, a1 + 1) for j in R for k in R]
        codes += [(0, 0, 0, i, j, 0) for i in range(1, a2 + 1) for j in R]
        codes += [(0, 0, 0, 0, 0, i) for i in range(1, a3 + 1)]
        assert len(codes) == r
        self.moves = {tuple(2 * x for x in c): e for c, e in zip(codes, rest)}
        self.ways = {}

    def way(self, a, b):
        if a not in self.ways:
            back, todo = {a: None}, deque([a])
            while todo:
                x = todo.popleft()
                for y in self.tree[x]:
                    if y not in back:
                        back[y] = x
                        todo.append(y)
            self.ways[a] = {}
            for y in back:
                w = [y]
                while back[w[-1]] is not None:
                    w.append(back[w[-1]])
                self.ways[a][y] = w[::-1]
        return self.ways[a][b]


def legal_poses(M):
    k = M.sizes
    N = len(k)
    fit = [[[sum(1 << y for y in range(k[j]) if M.ok(i, x, j, y)) for j in range(i + 1, N)] for x in range(k[i])] for i in range(N)]
    out = []

    def rec(i, p, m):
        if i == N:
            out.append(tuple(p))
            return
        for x in range(k[i]):
            if m[0] >> x & 1:
                m2 = [u & v for u, v in zip(m[1:], fit[i][x])]
                if all(m2):
                    rec(i + 1, p + [x], m2)
    rec(0, [], [(1 << s) - 1 for s in k])
    return out


def pieces(nodes, near):
    left, out = set(nodes), 0
    while left:
        todo = [left.pop()]
        out += 1
        while todo:
            for q in near(todo.pop()):
                if q in left:
                    left.remove(q)
                    todo.append(q)
    return out


def loops(P):
    """pieces and independent loops of the filled complex, over the field with two elements"""
    S = set(P)
    up = lambda p, i: p[:i] + (p[i] + 1,) + p[i + 1:]
    N = len(P[0])
    edge = {}
    for p in P:
        for i in range(N):
            if up(p, i) in S:
                edge[p, i] = len(edge)
    parent = {p: p for p in P}

    def find(p):
        while parent[p] != p:
            parent[p] = parent[parent[p]]
            p = parent[p]
        return p
    parts = len(P)
    for p, i in edge:
        a, b = find(p), find(up(p, i))
        if a != b:
            parent[a] = b
            parts -= 1
    pivot, rank = {}, 0
    for (p, i) in edge:
        for j in range(i + 1, N):
            if (p, j) in edge and (up(p, j), i) in edge:          # three corners legal, test the fourth
                if (up(p, i), j) in edge:
                    v = 0
                    for e in ((p, i), (p, j), (up(p, j), i), (up(p, i), j)):
                        v ^= 1 << edge[e]
                    while v:
                        t = v.bit_length()
                        if t in pivot:
                            v ^= pivot[t]
                        else:
                            pivot[t] = v
                            rank += 1
                            break
    return parts, len(edge) - len(P) + parts - rank


def check(n, edges, deep):
    M = Machine(n, edges)
    P = legal_poses(M)
    S = set(P)

    def near(p):
        for i in range(len(p)):
            for d in (-1, 1):
                q = p[:i] + (p[i] + d,) + p[i + 1:]
                if q in S:
                    yield q
    name = {p: M.name(p) for p in P}
    groups = {}
    for p in P:
        groups.setdefault(name[p], []).append(p)
    assert sorted(groups) == sorted([('v', v) for v in range(n)] + [('e',) + e for e in edges])
    touch = {g: set() for g in groups}
    for p in P:
        for q in near(p):
            touch[name[p]].add(name[q])
    for g, c in groups.items():
        assert pieces(c, near) == 1, (edges, g)
        t = touch[g] - {g}
        if g[0] == 'e':
            assert t == {('v', g[1]), ('v', g[2])}, (edges, g, t)
        else:
            assert all(x[0] == 'e' for x in t)
    if deep:
        k = len(components(n, edges))
        assert loops(P) == (k, len(edges) - n + k), edges
    return len(P)


def places(n):
    """number of places of the longest bar that is enough for every puzzle with n states"""
    c, h, A, H, q, w = shape(n)
    total, kinds, rank, s = 0, 0, 0, 1                           # most different ranks of the pieces
    while True:
        while (s - 1) * (s - 2) // 2 < rank:
            s += 1
        if total + s > n:
            break
        total += s
        kinds += 1
        rank += 1
    entries = kinds + n // (w + 1)
    return max(3, 2 * entries - 1, 2 * w - 1, 2 * q + 1, 2 * c + 1, h, A, H)


def puzzles_by_loops(n):
    """logarithm (base 2) of a number of puzzles on n states that differ in the loops of their pieces"""
    best = 0
    for s in range(3, 4 * cube_up(n) + 3):
        c, R = n // s, (s - 1) * (s - 2) // 2
        best = max(best, (math.lgamma(R + c + 1) - math.lgamma(R + 1) - math.lgamma(c + 1)) / math.log(2))
    return best


def main():
    done = most = 0
    for n in range(1, 5):
        pairs = list(itertools.combinations(range(n), 2))
        for m in range(0, 1 << len(pairs), 1 if n < 4 else 5):
            edges = [e for i, e in enumerate(pairs) if m >> i & 1]
            most = max(most, check(n, edges, n < 4 or m % 15 == 0))
            done += 1
    print(done, 'labelled puzzles with at most four states, at most', most, 'poses')
    ring = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    for n, edges in ((5, ring), (5, [(0, 1), (0, 2), (1, 2)]), (5, list(itertools.combinations(range(5), 2)))):
        print(n, 'states', len(edges), 'moves', check(n, edges, False), 'poses')
    worst = max(places(n) / n ** (2 / 3) for n in list(range(1000, 200000, 997)))
    assert worst <= 3
    print('longest bar at most', round(worst, 3), 'n^(2/3) for sampled n from 1000 to 200000')
    for n in (10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7):
        low = math.sqrt(2 * puzzles_by_loops(n))
        print('n =', n, ' bars times longest bar: 16 *', places(n), '=', 16 * places(n), ' at least', round(low), 'for every machine')


if __name__ == '__main__':
    main()
