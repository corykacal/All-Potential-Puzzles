"""Small exact checks of research/universal/exact_travel.md. All homology is over F_2.

python3 exact_travel_check.py chains [trials] [seed]
    Housings made of unit cubes, faces, edges and corners in a grid, with the meters x, y, z at their
    minimum. The space of plays is the complex of cube chains (Ziemianski, arXiv 1901.05206,
    Theorem 7.6): a chain runs through cubes that touch at their last and first corner, and a cube of
    dimension n contributes a cell of dimension n-1. By Theorem 1 a component with H_1 = 0 has a
    fundamental group with finite abelianization, which is trivial, so all its homology must vanish.
    The same test in a four-dimensional grid must fail. That is the control. The program first compares
    the grids without their solid cells with the published ranks of Raussen and Ziemianski, quoted as
    Theorem 1.1 in arXiv 1512.05978.
python3 exact_travel_check.py hunt [steps] [seed]
    Looks for a violation by local search instead of by chance, in dimension 3 and in dimension 4.
python3 exact_travel_check.py windows [trials] [seed]
    Two planar gates P, R and the steps |r-p| <= 1 in both coordinates, P without holes. Let E' be the
    space of pairs and W the part over a convex window D of R. Properties (i) and (ii) of the window
    lemma give H_2(E') = 0 and H_2(E',W) = 0. Control: a window that is not convex.
python3 exact_travel_check.py spheres
    Section 5: the least travel of w is twice the sum of the arch heights, and the affordable arch
    choices form a sphere.
"""
import heapq, itertools, random, sys
from collections import Counter
from math import comb


def rank(rows):
    piv, r = {}, 0
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                r += 1
                break
    return r


def betti(cells, faces, dim):
    """Betti numbers of the chain complex on `cells`; faces outside `cells` are dropped (relative)."""
    by = {}
    for c in cells:
        by.setdefault(dim(c), []).append(c)
    top = max(by) if by else -1
    rk = {0: 0, top + 1: 0}
    for d in range(1, top + 1):
        ix = {c: i for i, c in enumerate(by.get(d - 1, []))}
        rows = []
        for c in by.get(d, []):
            v = 0
            for f in faces(c):
                if f in ix:
                    v ^= 1 << ix[f]
            rows.append(v)
        rk[d] = rank(rows)
    return [len(by.get(d, [])) - rk[d] - rk[d + 1] for d in range(top + 1)]


# ---------------------------------------------------------------- cube chains

def bits(m):
    return [i for i in range(8) if m >> i & 1]


def cube_faces(c):
    p, m = c
    for i in bits(m):
        q = list(p)
        q[i] += 1
        yield (p, m ^ 1 << i)
        yield (tuple(q), m ^ 1 << i)


def grid_cubes(size):
    n = len(size)
    return [(p, m) for m in range(1 << n) for p in itertools.product(*[range(s + 1) for s in size])
            if all(p[i] < size[i] for i in bits(m))]


def close(cubes):
    out, todo = set(), list(cubes)
    while todo:
        c = todo.pop()
        if c not in out:
            out.add(c)
            todo += cube_faces(c)
    return out


def last(c):
    return tuple(x + (c[1] >> i & 1) for i, x in enumerate(c[0]))


def chains(Q, size):
    at = {}
    for c in Q:
        if c[1]:
            at.setdefault(c[0], []).append(c)
    memo = {}

    def go(p):
        if p == tuple(size):
            return [()]
        if p not in memo:
            memo[p] = [(c,) + r for c in at.get(p, []) for r in go(last(c))]
        return memo[p]
    return go((0,) * len(size))


def chain_dim(ch):
    return sum(bin(c[1]).count("1") - 1 for c in ch)


def chain_faces(ch):
    """Split one cube: first the directions in A, then the others. Facets of a permutohedron."""
    for k, (p, m) in enumerate(ch):
        a = (m - 1) & m
        while a:
            q = tuple(x + (a >> i & 1) for i, x in enumerate(p))
            yield ch[:k] + ((p, a), (q, m ^ a)) + ch[k + 1:]
            a = (a - 1) & m


def components(cells):
    up = {c: c for c in cells}

    def find(c):
        while up[c] != c:
            up[c] = up[up[c]]
            c = up[c]
        return c
    for c in cells:
        for f in chain_faces(c):
            a, b = find(c), find(f)
            if a != b:
                up[a] = b
    out = {}
    for c in cells:
        out.setdefault(find(c), []).append(c)
    return list(out.values())


def shapes(Q, size):
    return [betti(c, chain_faces, chain_dim) for c in components(chains(Q, size))]


def bad(b):
    return len(b) > 1 and b[1] == 0 and any(b[2:])


def random_housing(size, rng):
    dens = [rng.choice((0, .3, .6, .9, 1)) for _ in range(len(size) + 1)]
    dens[1] = rng.choice((.6, .9, 1, 1))
    return close(c for c in grid_cubes(size) if rng.random() < dens[bin(c[1]).count("1")] * .8)


def run_known():
    for size in ((1, 1, 1), (2, 1, 1), (2, 2, 1), (2, 2, 2), (3, 2, 2), (3, 3, 2), (1, 1, 1, 1), (2, 2, 1, 1)):
        n = len(size)
        (b,) = shapes({c for c in grid_cubes(size) if c[1] != (1 << n) - 1}, size)
        want = [0] * len(b)
        for m in range(min(size) + 1):
            r = 1
            for k in size:
                r *= comb(k, m)
            want[m * (n - 2)] = r
        assert b == want, (size, b, want)
    print("grids without solid cells agree with the published ranks")


def run_chains(trials, seed):
    run_known()
    rng = random.Random(seed)
    # every housing between the edges and the full 2 x 1 x 1 block
    size = (2, 1, 1)
    G = grid_cubes(size)
    edges = [c for c in G if bin(c[1]).count("1") < 2]
    squares = [c for c in G if bin(c[1]).count("1") == 2]
    solids = [c for c in G if c[1] == 7]
    seen = Counter()
    for k in range(1 << len(squares)):
        S = {c for i, c in enumerate(squares) if k >> i & 1}
        free = [c for c in solids if all(f in S for f in cube_faces(c))]
        for j in range(1 << len(free)):
            Q = set(edges) | S | {c for i, c in enumerate(free) if j >> i & 1}
            for b in shapes(Q, size):
                assert not bad(b), (Q, b)
                seen["loops" if sum(b) > 1 else "point"] += 1
    print("all housings 2x1x1 with every edge:", dict(seen))
    for size in ((2, 2, 1), (2, 2, 2), (3, 2, 1), (3, 2, 2)):
        seen, most = Counter(), 0
        for _ in range(trials):
            for b in shapes(random_housing(size, rng), size):
                assert not bad(b), b
                seen["H_2" if any(b[2:]) else "loops" if len(b) > 1 and b[1] else "point"] += 1
                most = max([most] + [x for x in b[2:]])
        print("random housings", size, "components", dict(seen), "largest H_2", most)
    for size in ((1, 1, 1, 1), (2, 1, 1, 1)):
        hits = 0
        for _ in range(trials):
            hits += any(bad(b) for b in shapes(random_housing(size, rng), size))
        print("control in dimension 4", size, "violations", hits, "of", trials)
        assert hits
    shell = close(c for c in grid_cubes((1,) * 4) if c[1] != 15)
    assert shapes(shell, (1,) * 4) == [[1, 0, 1]]
    assert shapes(close(c for c in grid_cubes((1,) * 3) if c[1] != 7), (1,) * 3) == [[1, 1]]
    print("hollow cube: circle in dimension 3, sphere in dimension 4")


def hunt(size, steps, rng):
    """Minimize H_1 of a component that has higher homology. Returns the best value of H_1."""
    G = [c for c in grid_cubes(size) if c[1]]

    def score(Q):
        best = (99, 0)
        for b in shapes(Q, size):
            if any(b[2:]):
                best = min(best, (b[1], -sum(b[2:])))
        return best
    solid = len(size)
    Q = close(c for c in G if bin(c[1]).count("1") < solid)
    now = score(Q)
    best = now
    for t in range(steps):
        c = rng.choice(G)
        if c in Q:
            new = {q for q in Q if c not in close([q])}
        else:
            new = Q | close([c])
        s = score(new)
        if s[0] < 99 and (s <= now or rng.random() < .15 * (1 - t / steps)):
            Q, now = new, s
            best = min(best, now)
        if best[0] == 0:
            break
    return best[0], t + 1


def run_hunt(steps, seed):
    rng = random.Random(seed)
    for size in ((2, 2, 2), (3, 2, 2), (3, 3, 2)):
        res = [hunt(size, steps, rng) for _ in range(4)]
        print("dimension 3", size, "least H_1 beside higher homology:", [r[0] for r in res])
        assert all(r[0] > 0 for r in res)
    for size in ((2, 1, 1, 1), (2, 2, 1, 1)):
        res = [hunt(size, steps, rng) for _ in range(2)]
        print("dimension 4", size, "least H_1 beside higher homology:", res)
        assert any(r[0] == 0 for r in res)


# ---------------------------------------------------------------- windows

def strip(n):
    """Triangulation of {(a,b) in [0,n]^2 : |b-a| <= 1}, every simplex a set of integer points."""
    S = set()
    for i, j in itertools.product(range(n), repeat=2):
        for t in ([(i, j), (i + 1, j), (i + 1, j + 1)], [(i, j), (i, j + 1), (i + 1, j + 1)]):
            for k in (1, 2, 3):
                for s in itertools.combinations(t, k):
                    if all(abs(x - y) <= 1 for x, y in s):
                        S.add(frozenset(s))
    return S


def shadow(s, k):
    v = [p[k] for p in s]
    return min(v) + max(v)                       # even: a grid point, odd: an open unit interval


def sides(c):
    return [c - 1, c + 1] if c % 2 else []


def flat_faces(c):
    return [(u, c[1]) for u in sides(c[0])] + [(c[0], v) for v in sides(c[1])]


def flat(n, rng):
    den = rng.choice([(.3, .3, .3), (.2, .5, .1), (.1, .3, .5), (.5, .6, 0)])
    P = set()
    for c in itertools.product(range(2 * n + 1), repeat=2):
        if rng.random() < den[c[0] % 2 + c[1] % 2]:
            for u in [c[0]] + sides(c[0]):
                for v in [c[1]] + sides(c[1]):
                    P.add((u, v))
    return P


def pair_faces(c):
    s, t = c
    return ([(s - {p}, t) for p in s] if len(s) > 1 else []) + ([(s, t - {p}) for p in t] if len(t) > 1 else [])


def run_windows(trials, seed, n=3):
    rng = random.Random(seed)
    info = [(s, shadow(s, 0), shadow(s, 1)) for s in strip(n)]
    dim = lambda c: len(c[0]) + len(c[1]) - 2
    fdim = lambda c: c[0] % 2 + c[1] % 2
    count = Counter()
    disc = {(s, t): (b1, d1) for s, a, b1 in info for t, c, d1 in info}
    inner = [c for c, (u, v) in disc.items() if 0 < u < 2 * n and 0 < v < 2 * n]
    assert betti(disc, pair_faces, dim)[:3] == [1, 0, 0] and betti(inner, pair_faces, dim)[2] == 1
    print("control: for two full squares the rim as a window gives H_2(E',W) of rank 1")
    for _ in range(trials):
        while True:
            P = flat(n, rng)
            b = betti(P, flat_faces, fdim)
            if P and (len(b) < 2 or b[1] == 0):
                break
        R = flat(n, rng)
        Y = {(s, t): (b1, d1) for s, a, b1 in info for t, c, d1 in info if (a, c) in P and (b1, d1) in R}
        if not Y:
            continue
        b = betti(Y, pair_faces, dim)
        assert not any(b[2:]), b
        x0, x1 = sorted(rng.choices(range(2 * n + 1), k=2))
        y0, y1 = sorted(rng.choices(range(2 * n + 1), k=2))
        x0, x1, y0, y1 = x0 // 2 * 2, (x1 + 1) // 2 * 2, y0 // 2 * 2, (y1 + 1) // 2 * 2
        rel = betti([c for c, (u, v) in Y.items() if not (x0 <= u <= x1 and y0 <= v <= y1)], pair_faces, dim)
        assert not any(rel[2:]), rel
        count["loops" if len(b) > 1 and b[1] else "no loops"] += 1
    print("convex windows", dict(count), "all with H_2(E') = H_2(E',W) = 0")


# ---------------------------------------------------------------- spheres

def least_w(points):
    """Least travel of w=x-y for monotone x and y through the given points (x,y), on a grid of 1/8."""
    total = 0
    for (x0, y0), (x1, y1) in zip(points, points[1:]):
        dist, heap = {(x0, y0): 0}, [(0, x0, y0)]
        while heap:
            d, x, y = heapq.heappop(heap)
            if (x, y) == (x1, y1):
                break
            if d > dist[x, y]:
                continue
            for dx, dy in ((1, 0), (0, 1), (1, 1)):
                q = (x + dx, y + dy)
                if q[0] <= x1 and q[1] <= y1 and d + abs(dx - dy) < dist.get(q, 1 << 30):
                    dist[q] = d + abs(dx - dy)
                    heapq.heappush(heap, (dist[q],) + q)
        total += dist[x1, y1]
    return total


def run_spheres():
    for n in (1, 2, 3):
        for s in itertools.product((-4, -2, 0, 2, 4), repeat=n):      # eighths
            pts, h = [(0, 0)], []
            for i, v in enumerate(s):
                u, w = 32 * i + 16 + v, 8 - 2 * abs(v)
                h.append(w)
                pts += [((u + w) // 2, (u - w) // 2), (16 * (i + 1), 16 * (i + 1))]
            assert least_w(pts) == 2 * sum(h)
    print("least travel of w is twice the sum of the arch heights: n=1,2,3")
    for n in range(1, 7):
        cells = [c for c in itertools.product(range(5), repeat=n) if not all(x in (1, 2, 3) for x in c)]
        faces = lambda c: [c[:i] + (v,) + c[i + 1:] for i in range(n) for v in sides(c[i])]
        b = betti(cells, faces, lambda c: sum(x % 2 for x in c))
        b += [0] * (n - len(b))
        want = [0] * n
        want[0] += 1
        want[n - 1] += 1
        assert b == want, b
    print("affordable arch choices have the homology of S^(n-1): n=1..6")


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "all"
    k = int(sys.argv[2]) if len(sys.argv) > 2 else None
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    if what in ("spheres", "all"):
        run_spheres()
    if what in ("windows", "all"):
        run_windows(k or 60, seed)
    if what in ("chains", "all"):
        run_chains(k or 150, seed)
    if what in ("hunt", "all"):
        run_hunt(k or 250, seed)
