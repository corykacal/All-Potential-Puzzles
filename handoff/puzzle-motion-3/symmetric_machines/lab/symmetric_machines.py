"""Machines that have the symmetry of their puzzle.

A machine is a list of bars with places 0, 1, ..., m-1 and a rule for every ordered pair of bars.
Nothing here trusts a proof. Every claim is checked by flooding the legal poses.

    python -B lab/symmetric_machines.py row 5        the row in which one always stays in
    python -B lab/symmetric_machines.py ring 5       the same with contacts between neighbours only
    python -B lab/symmetric_machines.py graph 5 01 12 23 34 40
    python -B lab/symmetric_machines.py home 5       the ring puzzle and its shortest play
    python -B lab/symmetric_machines.py search 5     the longest ring puzzles of this kind
"""
import sys
from collections import deque
from itertools import combinations, permutations, product


def legal_poses(k, m, fits):
    """All poses p with fits(i, j, p[i], p[j]) for all i != j, by extension."""
    out = [()]
    for i in range(k):
        out = [p + (x,) for p in out for x in range(m)
               if all(fits(i, j, x, p[j]) and fits(j, i, p[j], x) for j in range(i))]
    return out


def steps(p, m, legal):
    for i in range(len(p)):
        for x in (p[i] - 1, p[i] + 1):
            if 0 <= x < m:
                q = p[:i] + (x,) + p[i + 1:]
                if q in legal:
                    yield i, q


def flood(start, m, legal, keep=lambda p: True):
    seen = {start}
    todo = deque([start])
    while todo:
        for _, q in steps(todo.popleft(), m, legal):
            if q not in seen and keep(q):
                seen.add(q)
                todo.append(q)
    return seen


def jams(k, m, fits, on, allowed):
    """Check exactness apart from jams for the settings in `allowed` (sets of bars that are on).

    Returns (number of legal poses with an allowed setting, number of jams). Raises if the machine
    is not exact."""
    legal = set(legal_poses(k, m, fits))

    def read(p):
        return frozenset(i for i in range(k) if p[i] in on)
    good = {p for p in legal if read(p) in allowed}
    fibres = {}
    change = set()
    for p in good:
        s = read(p)
        fibres.setdefault(s, []).append(p)
        for _, q in steps(p, m, legal):
            assert q in good, ("leads out", p, q)
            if read(q) != s:
                change.add((s, read(q)))
    assert set(fibres) == set(allowed), "a setting is missing"
    for s, ps in fibres.items():
        assert len(flood(ps[0], m, legal, lambda q: read(q) == s)) == len(ps), ("cut", s)
    for s in allowed:
        for i in range(k):
            t = s ^ {i}
            if t in allowed:
                assert (s, t) in change, ("no exit", s, t)
    return len(good), len(legal) - len(good)


def nonempty(k):
    return {frozenset(c) for r in range(1, k + 1) for c in combinations(range(k), r)}


# The row in which one always stays in. Place 0 is in. One rule for all pairs, k+1 places.
def row_rule(i, j, x, y):
    if x > y:
        x, y = y, x
    return not (x == 1 and y in (1, 2) or x == y >= 3)


# The ring with contacts between neighbours only, four places. j = i+1 is the next bar.
# A bar on 1 or 3 wants the next bar on 3 or in.
RING = {(1, 1), (1, 2), (3, 1), (3, 2)}


def ring_rule(k):
    def fits(i, j, x, y):
        if (i + 1) % k == j and (x, y) in RING:
            return False
        return not ((j + 1) % k == i and (y, x) in RING)
    return fits


# Four bars with three places on a ring. Place 2 is in, no jam at all.
def square_rule(i, j, x, y):
    return (x, y) != ((1, 1) if (i - j) % 4 == 2 else (0, 0))


# Three switches with two places (1 is on) and three hidden levers, one for every two switches.
def levers_legal(p):
    """p = (t0, t1, t2, h01, h12, h20). A lever stands at 0 or 2 on one of its switches or at 1."""
    t, h = p[:3], p[3:]
    ends = ((0, 1), (1, 2), (2, 0))
    return h.count(1) <= 1 and all(x == 1 or t[ends[i][x // 2]] for i, x in enumerate(h))


def cliques(n, edges):
    e = {frozenset(x) for x in edges}
    return {s for s in nonempty(n) if all(frozenset(c) in e for c in combinations(s, 2))}


def graph_rule(edges, gate=row_rule):
    """The gate together with a post between any two states that are not joined."""
    e = {frozenset(x) for x in edges}

    def fits(i, j, x, y):
        return gate(i, j, x, y) and not (x == y == 0 and frozenset((i, j)) not in e)
    return fits


def subdivide(n, edges):
    return n + len(edges), [(u, n + a) for a, uv in enumerate(edges) for u in uv]


def euler(k, m, fits, poses):
    """Vertices minus edges plus squares and so on, over all filled cubes of the given poses."""
    def ok(i, j, a, b):
        return all(fits(i, j, x, y) and fits(j, i, y, x) for x in a for y in b)

    total = 0
    for p in poses:
        part = [((), 1)]
        for i in range(k):
            nxt = []
            for cells, sign in part:
                for c, s in (((p[i],), sign), ((p[i], p[i] + 1), -sign)):
                    if c[-1] < m and all(ok(i, j, c, d) for j, d in enumerate(cells)):
                        nxt.append((cells + (c,), s))
            part = nxt
        total += sum(s for _, s in part)
    return total


def symmetries(n, edges):
    e = {frozenset(x) for x in edges}
    return [g for g in permutations(range(n)) if {frozenset(g[x] for x in f) for f in e} == e]


def invariant(k, m, fits, g, track=lambda x: x):
    """Does moving bar i to bar g[i], with every place x sent to track(x), keep the rules?"""
    return all(fits(i, j, x, y) == fits(g[i], g[j], track(x), track(y))
               for i in range(k) for j in range(k) if i != j for x in range(m) for y in range(m))


# |A| sides with an arrow chain each. Places S=0, L=1, R=2, N=3. The last bar has no R and N=2.
def sides_machine(n, edges, group):
    """Bars (a, v) for a in the group and v a state. Side a is ordered by the images of 0, 1, ..."""
    e = {frozenset(x) for x in edges}
    bars = [(a, v) for a in group for v in range(n)]
    rank = {(a, v): a.index(v) for a in group for v in range(n)}

    def top(b):
        return 2 if rank[b] == n - 1 else 3

    def alone(b, x):
        return x <= top(b) and x + rank[b] >= 2

    def points(b, c, x, y):
        d = rank[c] - rank[b]
        return b[0] == c[0] and x == 2 < top(b) and (d, y) in ((1, 1), (2, 0))

    def fits(b, c, x, y):
        if points(b, c, x, y) or points(c, b, y, x):
            return False
        both = x == top(b) and y == top(c)
        return not (both and b[1] != c[1] and frozenset((b[1], c[1])) not in e)
    return bars, top, alone, fits


# The ring puzzle. A counter on 1 needs its left neighbour on 3. Neighbours are never both on 3.
def home_ok(left, right):
    return not (right == 1 and left != 3 or left == right == 3)


def home_moves(p):
    k = len(p)
    for i in range(k):
        for x in (p[i] - 1, p[i] + 1):
            if 0 <= x <= 3 and home_ok(p[i - 1], x) and home_ok(x, p[(i + 1) % k]):
                yield i, p[:i] + (x,) + p[i + 1:]


def home_plays(k):
    """Length and list of all shortest plays from all on 2 to all but one on 0, and the poses."""
    start = (2,) * k
    dist, ways, todo = {start: 0}, {start: [[start]]}, deque([start])
    while todo:
        p = todo.popleft()
        for _, q in home_moves(p):
            if q not in dist:
                dist[q] = dist[p] + 1
                ways[q] = []
                todo.append(q)
            if dist[q] == dist[p] + 1:
                ways[q] += [w + [q] for w in ways[p][:3]]
    best = min(d for p, d in dist.items() if p.count(0) >= k - 1)
    return best, [w for p, d in dist.items() if d == best and p.count(0) >= k - 1
                  for w in ways[p]], dist


def search(k, m=4):
    """All rings of k counters with m places and one rule for a counter and the next one.

    Start: all on a. Goal: at least k-1 on b. Returns the longest shortest play among the rules
    with at most 2k shortest plays, and the longest among those where the number of counters on
    the goal place never has to fall, each with one example."""
    best = [(0,), (0,)]
    place = [m ** i for i in range(k)]
    for r in range(1 << m * m):
        flip = turn = 0
        for x in range(m):
            for y in range(m):
                if r >> (x * m + y) & 1:
                    turn |= 1 << (y * m + x)
                    flip |= 1 << ((m - 1 - x) * m + m - 1 - y)
        if turn < r or flip < r:
            continue
        ok = [[r >> (x * m + y) & 1 for y in range(m)] for x in range(m)]
        near = {}

        def moves(p):
            if p not in near:
                x = [p // q % m for q in place]
                near[p] = [p + (y - x[i]) * place[i] for i in range(k) for y in (x[i] - 1, x[i] + 1)
                           if 0 <= y < m and ok[x[i - 1]][y] and ok[y][x[(i + 1) % k]]]
            return near[p]
        for a in range(m):
            if not ok[a][a]:
                continue
            start = a * sum(place)
            dist, ways, line = {start: 0}, {start: 1}, [start]
            for p in line:
                for q in moves(p):
                    if q not in dist:
                        dist[q], ways[q] = dist[p] + 1, 0
                        line.append(q)
                    if dist[q] == dist[p] + 1:
                        ways[q] += ways[p]
            for b in range(m):
                if b == a:
                    continue
                home = {p: sum(p // q % m == b for q in place) for p in line}
                goal = [p for p in line if home[p] >= k - 1]
                if not goal:
                    continue
                n = min(dist[p] for p in goal)
                plays = sum(ways[p] for p in goal if dist[p] == n)
                if plays > 2 * k or n <= best[1][0]:
                    continue
                best[0] = max(best[0], (n, plays, r, a, b))
                seen = set(goal)
                for p in goal:
                    for q in moves(p):
                        if q not in seen and home[q] <= home[p]:
                            seen.add(q)
                            goal.append(q)
                if len(seen) == len(line):
                    best[1] = max(best[1], (n, plays, r, a, b))
    return best


def sides_poses(bars, alone, fits):
    out = [()]
    for i, b in enumerate(bars):
        out = [p + (x,) for p in out for x in range(4)
               if alone(b, x) and all(fits(b, bars[j], x, p[j]) for j in range(i))]
    return out


def main(a):
    if a[0] in ('row', 'ring'):
        k = int(a[1])
        m, fits = (k + 1, row_rule) if a[0] == 'row' else (4, ring_rule(k))
        print('%d bars, %d places, poses and jams: %s' % (k, m, jams(k, m, fits, {0}, nonempty(k))))
    elif a[0] == 'graph':
        n, edges = int(a[1]), [(int(x[0]), int(x[1])) for x in a[2:]]
        good = jams(n, n + 1, graph_rule(edges), {0}, cliques(n, edges))
        g = symmetries(n, edges)
        assert all(invariant(n, n + 1, graph_rule(edges), x) for x in g)
        print('%d bars, %d symmetries, poses and jams: %s' % (n, len(g), good))
    elif a[0] == 'search':
        for name, b in zip(('longest', 'longest without a step back'), search(int(a[1]))):
            print('%s: %d moves, %d plays, rule %d, start %d, goal %d' % ((name,) + b))
    else:
        n, plays, dist = home_plays(int(a[1]))
        print(n, 'moves,', len(plays), 'shortest plays,', len(dist), 'poses')
        print(' '.join(''.join(map(str, p)) for p in plays[0]))


if __name__ == '__main__':
    main(sys.argv[1:] or ['home', '5'])
