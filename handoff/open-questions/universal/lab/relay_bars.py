# State: unfinished. Search works to ten vertices. Families and checks are being added.
"""Which median graphs need a relay bar?

A relay is a hidden bar that settles a contact between two parallel bars. See
research/bars/relay_bars_median.md for the definitions and the proofs.

    python -B lab/relay_bars.py 9          all median graphs with at most 9 vertices, two and three directions
    python -B lab/relay_bars.py --families the larger families of the note
    python -B lab/relay_bars.py --relays   one relay and two independent conflicts, by brute force

Words used below.
  half      a half-space of the graph, as a bit mask of vertices. Halves 2w and 2w+1 belong to wall w.
  conflict  two disjoint halves with no half-space strictly between. Their bars must touch.
  bars      every wall lies on one bar, and the halves of one bar are nested.
"""
from itertools import combinations, product
import sys


# ---------------------------------------------------------------- median graphs

def halves(adj):
    """Two half-spaces for each wall. adj is a list of bit masks."""
    n = len(adj)
    dist = []
    for s in range(n):
        d, front, seen, r = [0]*n, 1 << s, 1 << s, 0
        while front:
            r += 1
            new = 0
            for v in range(n):
                if front >> v & 1:
                    new |= adj[v]
            front = new & ~seen
            seen |= front
            for v in range(n):
                if front >> v & 1:
                    d[v] = r
        if seen != (1 << n)-1:
            raise ValueError("not connected")
        dist.append(d)
    out, seen = [], set()
    for u in range(n):
        for v in range(u+1, n):
            if adj[u] >> v & 1:
                near = sum(1 << w for w in range(n) if dist[u][w] < dist[v][w])
                if near not in seen:
                    far = (1 << n)-1-near
                    seen |= {near, far}
                    out += [near, far]
    return out


def is_median(adj):
    """Directly from the definition. Used only to check the generator."""
    n = len(adj)
    H = halves(adj)
    dist = lambda u, v: sum((h >> u & 1) != (h >> v & 1) for h in H[::2])
    true = []
    for s in range(n):
        d, line = {s: 0}, [s]
        for u in line:
            for v in range(n):
                if adj[u] >> v & 1 and v not in d:
                    d[v] = d[u]+1
                    line.append(v)
        true.append(d)
    between = [[sum(1 << w for w in range(n) if true[u][w]+true[w][v] == true[u][v])
                for v in range(n)] for u in range(n)]
    for x, y, z in combinations(range(n), 3):
        m = between[x][y] & between[y][z] & between[x][z]
        if m == 0 or m & (m-1):
            return False
    return all(true[u][v] == dist(u, v) for u in range(n) for v in range(n))


def convex_sets(adj):
    """All nonempty convex sets. In a median graph they are the intersections of half-spaces."""
    full = (1 << len(adj))-1
    H = halves(adj) if len(adj) > 1 else []
    found, line = {full}, [full]
    for c in line:
        for h in H:
            if c & h and c & h not in found:
                found.add(c & h)
                line.append(c & h)
    return found


def colours(adj):
    """Colour refinement. Returns one colour per vertex, comparable between graphs."""
    n = len(adj)
    c = [0]*n
    for _ in range(n):
        c = [hash((c[v], tuple(sorted(c[w] for w in range(n) if adj[v] >> w & 1)))) for v in range(n)]
    return c


def same_graph(a, ca, b, cb):
    """An isomorphism test by backtracking along the colours."""
    n = len(a)
    order = []
    left = set(range(n))
    while left:                                   # connected order
        v = max(left, key=lambda v: sum(a[v] >> u & 1 for u in order))
        order.append(v)
        left.remove(v)
    image = [-1]*n

    def go(r, used):
        if r == n:
            return True
        v = order[r]
        for w in range(n):
            if not used >> w & 1 and ca[v] == cb[w] and \
                    all((a[v] >> u & 1) == (b[w] >> image[u] & 1) for u in order[:r]):
                image[v] = w
                if go(r+1, used | 1 << w):
                    return True
        return False
    return go(0, 0)


def median_graphs(top):
    """All median graphs with at most `top` vertices up to isomorphism, as a list of lists. Every one is
    a smaller one with a copy of a convex set glued on by a matching (Mulder's peripheral expansion)."""
    level = [[], [[0]]]
    shelf = [{} for _ in range(top+1)]
    for n in range(2, top+1):
        level.append([])
    for m in range(1, top):
        for g in level[m]:
            for c in convex_sets(g):
                size = bin(c).count('1')
                n = m+size
                if n > top:
                    continue
                name = {v: m+i for i, v in enumerate(v for v in range(m) if c >> v & 1)}
                new = [g[v] | (1 << name[v] if v in name else 0) for v in range(m)]
                new += [1 << v | sum(1 << name[w] for w in name if g[v] >> w & 1) for v in name]
                col = colours(new)
                key = tuple(sorted(col))
                bucket = shelf[n].setdefault(key, [])
                if not any(same_graph(new, col, old, oc) for old, oc in bucket):
                    bucket.append((new, col))
                    level[n].append(new)
    return level


# ---------------------------------------------------------------- conflicts and bars

def conflicts(H):
    """Pairs of halves (as numbers) that are disjoint with nothing strictly between."""
    out = []
    for g, h in combinations(range(len(H)), 2):
        if g//2 != h//2 and H[g] & H[h] == 0 and \
                not any(l//2 not in (g//2, h//2) and H[g] & ~H[l] == 0 and H[l] & H[h] == 0
                        for l in range(len(H))):
            out.append((g, h))
    return out


def open_corners(adj, H):
    """The same conflicts read from the graph. Two neighbours of a vertex without a second common
    neighbour."""
    wall = {}
    out = set()
    n = len(adj)
    side = lambda u, v: next(i for i, h in enumerate(H) if h >> v & 1 and not h >> u & 1)
    for w in range(n):
        near = [v for v in range(n) if adj[w] >> v & 1]
        for u, v in combinations(near, 2):
            if adj[u] & adj[v] == 1 << w:
                out.add(tuple(sorted((side(w, u), side(w, v)))))
    return sorted(out)


def all_fewest(H):
    """Every way to put the walls on the fewest bars. A way is a tuple of links (g, h), disjoint halves
    of different walls that face each other on one bar."""
    N = len(H)
    near = [[h for h in range(N) if h//2 != g//2 and H[g] & H[h] == 0] for g in range(N)]
    best, out = [-1], []

    def go(g, used, links):
        while g < N and used >> g & 1:
            g += 1
        if len(links)+(N-bin(used).count('1'))//2 < best[0]:
            return
        if g == N:
            if len(links) > best[0]:
                best[0] = len(links)
                out.clear()
            out.append(tuple(links))
            return
        for h in near[g]:
            if h > g and not used >> h & 1:
                go(g+1, used | 1 << g | 1 << h, links+[(g, h)])
        go(g+1, used | 1 << g, links)

    go(0, 0, [])
    return N//2-best[0], out


def bar_of(m, links):
    """The bar of each wall."""
    bar = list(range(m))
    def top(x):
        while bar[x] != x:
            x = bar[x]
        return x
    for g, h in links:
        bar[top(g//2)] = top(h//2)
    return [top(w) for w in range(m)]


def colourable(pairs, k):
    """Can the names in `pairs` be given k directions so that every pair crosses?"""
    near = {}
    for a, b in pairs:
        near.setdefault(a, set()).add(b)
        near.setdefault(b, set()).add(a)
    names = sorted(near, key=lambda a: -len(near[a]))
    got = {}

    def go(r):
        if r == len(names):
            return True
        a = names[r]
        for c in range(min(k, 1+max(got.values(), default=-1)+1)):
            if all(got.get(b) != c for b in near[a]):
                got[a] = c
                if go(r+1):
                    return True
                del got[a]
        return False
    return go(0)


def free_colourings(H, k):
    """Directions for the walls such that no half has two conflicts inside its own direction. These are
    exactly the layouts without a relay, with any number of bars."""
    m = len(H)//2
    by = [[] for _ in H]
    for g, h in conflicts(H):
        by[g].append(h)
        by[h].append(g)
    c = [None]*m

    def fits(g):
        return sum(c[h//2] == c[g//2] for h in by[g]) <= 1

    def go(w, used):
        if w == m:
            yield tuple(c)
            return
        for x in range(min(k, used+1)):
            c[w] = x
            if all(fits(g) for g in (2*w, 2*w+1)) and all(fits(h) for g in (2*w, 2*w+1) for h in by[g]
                                                         if c[h//2] == x):
                yield from go(w+1, max(used, x+1))
        c[w] = None
    return go(0, 0)


def bars_needed(H, colour):
    """The fewest bars for given directions. Conflicts inside one direction are links that are forced."""
    N = len(H)
    links = [(g, h) for g, h in conflicts(H) if colour[g//2] == colour[h//2]]
    used = {x for p in links for x in p}
    near = [[h for h in range(N) if h//2 != g//2 and H[g] & H[h] == 0 and colour[g//2] == colour[h//2]
             and h not in used] if g not in used else [] for g in range(N)]
    best = [0]

    def go(g, taken, count):
        while g < N and (g in taken or not near[g]):
            g += 1
        if g == N:
            best[0] = max(best[0], count)
            return
        if count+(N-g+1)//2 <= best[0]:
            return
        for h in near[g]:
            if h > g and h not in taken:
                go(g+1, taken | {h}, count+1)
        go(g+1, taken, count)

    go(0, frozenset(), 0)
    return N//2-len(links)-best[0]


def study(adj, k):
    """(fewest bars, fewest bars without a relay in k directions or None, largest star)."""
    H = halves(adj) if len(adj) > 1 else []
    d, ways = all_fewest(H)
    need = conflicts(H)
    star = biggest_star(adj)
    if d <= k:
        return d, d, star
    for links in ways:
        bar = bar_of(len(H)//2, links)
        if colourable({(bar[g//2], bar[h//2]) for g, h in need if bar[g//2] != bar[h//2]}, k):
            return d, d, star
    best = min((bars_needed(H, c) for c in free_colourings(H, k)), default=None)
    return d, best, star


def biggest_star(adj):
    """The most neighbours of one vertex, no two of them on a common square. A convex star."""
    best = 0
    n = len(adj)
    for w in range(n):
        near = [v for v in range(n) if adj[w] >> v & 1]
        fit = {v: {u for u in near if u != v and adj[u] & adj[v] == 1 << w} for v in near}

        def go(size, left):
            nonlocal best
            best = max(best, size)
            if size+len(left) <= best:
                return
            left = list(left)
            for i, v in enumerate(left):
                go(size+1, [u for u in left[i+1:] if u in fit[v]])
        go(0, near)
    return best


def local_block(adj, H, k):
    """True if the bars that can move at one vertex already need a relay."""
    near = {}
    for g, h in conflicts(H):
        near.setdefault(g, set()).add(h)
        near.setdefault(h, set()).add(g)
    for w in range(len(adj)):
        here = [next(i for i, h in enumerate(H) if h >> v & 1 and not h >> w & 1)
                for v in range(len(adj)) if adj[w] >> v & 1]
        here.sort(key=lambda g: -len(near.get(g, set()) & set(here)))
        col = {}

        def go(r):
            if r == len(here):
                return True
            g = here[r]
            for c in range(min(k, len(set(col.values()))+1)):
                col[g] = c
                if all(sum(col.get(h) == col[x] for h in near.get(x, ())) <= 1 for x in here[:r+1]):
                    if go(r+1):
                        return True
                del col[g]
            return False
        if not go(0):
            return True
    return False


def one_order(H, members, apart):
    """Intervals of one relay for the halves in `members` such that halves with a common vertex meet, the
    two halves of a wall meet, and the pairs in `apart` do not. Returns an order of left ends or None."""
    M = sorted(members)
    must = {g: {h for h in M if h != g and (h//2 == g//2 or H[g] & H[h])} for g in M}
    bad = {g: set() for g in M}
    for g, h in apart:
        bad[g].add(h)
        bad[h].add(g)
    dead = set()

    def go(started, order):
        if len(order) == len(M):
            return order
        key = frozenset(started)
        if key in dead:
            return None
        open_ = {h for h in started if must[h]-started}
        for g in M:
            if g not in started and not bad[g] & open_:
                got = go(started | {g}, order+[g])
                if got:
                    return got
        dead.add(key)
        return None
    return go(frozenset(), [])


def one_relay(H):
    """Directions 0 and 1 for the walls such that a single relay across the bars of direction 0 is enough.
    Returns (directions, order of left ends) or None. Here every wall of direction 0 is a bar of its own
    or sits on one bar with others. That makes no difference to the relay."""
    m = len(H)//2
    need = conflicts(H)
    for bits in sorted(range(1 << m), key=lambda b: bin(b).count('1')):
        side = [bits >> w & 1 for w in range(m)]
        count = {}
        for g, h in need:
            if side[g//2] == side[h//2] == 1:
                count[g] = count.get(g, 0)+1
                count[h] = count.get(h, 0)+1
        if max(count.values(), default=0) > 1:
            continue
        apart = [(g, h) for g, h in need if side[g//2] == side[h//2] == 0]
        order = one_order(H, {x for p in apart for x in (p[0], p[0] ^ 1, p[1], p[1] ^ 1)}, apart)
        if order is not None:
            return side, order
    return None


def edges(adj):
    return " ".join("%d-%d" % (u, v) for u in range(len(adj)) for v in range(u+1, len(adj))
                    if adj[u] >> v & 1)


def survey(top, ks=(2, 3)):
    """Counts for every number of vertices, and the first graphs of each kind."""
    level = median_graphs(top)
    for n in range(1, top+1):
        for g in level[n]:
            assert n > 8 or is_median(g)
            H = halves(g) if n > 1 else []
            assert conflicts(H) == open_corners(g, H)
            assert 2*all_fewest(H)[0] <= n or n == 1
        line = "%2d vertices, %5d median graphs." % (n, len(level[n]))
        for k in ks:
            got = [(study(g, k), g) for g in level[n]]
            never = [(s, g) for s, g in got if s[1] is None]
            more = [(s, g) for s, g in got if s[1] is not None and s[1] > s[0]]
            plain = [(s, g) for s, g in never if s[2] < 2*k+1]
            wide = [(s, g) for s, g in plain if not local_block(g, halves(g), k)]
            line += "\n   k=%d: %d need a relay, %d of them have no star with %d tips and %d no vertex that " \
                "forces it. %d need more bars instead." % (k, len(never), len(plain), 2*k+1, len(wide), len(more))
            if more:
                line += " At most %d more." % max(s[1]-s[0] for s, g in more)
            if k == 2:
                two = [g for s, g in never if one_relay(halves(g)) is None]
                line += " One relay is not enough for %d." % len(two)
                if two:
                    line += " "+edges(two[0])
            for name, found in (("relay", never), ("more bars", more), ("no star", plain),
                                ("no single vertex", wide)):
                if found and (k, name) not in survey.seen:
                    survey.seen.add((k, name))
                    for s, g in found[:6]:
                        line += "\n   first for k=%d, %s: bars %s, %s" % (k, name, s[:2], edges(g))
        print(line, flush=True)
    return level


survey.seen = set()


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1].isdigit():
        survey(int(sys.argv[1]))
    else:
        print(__doc__)
