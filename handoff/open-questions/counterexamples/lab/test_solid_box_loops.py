"""Loops of the small boxes of plates and rods.

The solids are written down again from proofs/PlatesOnRods.lean (`Plan.hollow`, `Plan.rod`,
`Plan.plate`, `plan`, `build`). Nothing is taken over from the theorems of that file. All whole
shifts of every part are tried, and two arrangements are compared cube by cube.

The space of a box. A point gives every part a real shift along every axis, and no two parts share
inner points. The planes "one coordinate is whole" and "the difference of two coordinates on one
axis is whole" cut this space into products of simplices. Corners are whole arrangements, edges are
steps of a group of parts by one cell along one axis. Every open cell is tested at an inner point
with exact fractions.
"""
import itertools, sys
from fractions import Fraction
from collections import defaultdict

# ---------------------------------------------------------------- the solids of the Lean file

def sharp(c):
    return not any((i, 1 - b) in c for (i, b) in c)

def solids(N, F):
    """Hollow, plates and rods as finite sets of cubes. A literal is (piece, 0 or 1)."""
    M = len(F)
    window = lambda x, z: 0 <= x < 8 * M and 2 <= x % 8 <= 3 and 0 <= z <= 1
    X, Y, Z = range(-3 - N, 8 * M + 5), range(-5 - M, 3 * N + M + 6), range(-4, N + 8)

    def hollow(x, y, z):
        return ((0 <= y < 3 * N and y % 3 != 0 and -1 - y // 3 <= x <= 8 * M
                 and -1 <= z <= 3 + N - y // 3)
                or (0 <= y <= 3 * N and y % 3 == 0 and window(x, z))
                or (y in (-1, 3 * N + 1) and 0 <= x < 8 * M and 2 <= x % 8 <= 5 and 0 <= z <= 1)
                or (y <= -2 and -1 - x // 8 <= y and window(x, z))
                or (3 * N + 2 <= y <= 3 * N + M - x // 8 and window(x, z)))

    def arm(r, y):
        return sharp(F[r]) and any(y == 3 * i + (1 if b else 2) for i, b in F[r])

    def stop(r, k, i):
        c = F[r] * 3
        return k < len(c) and c[k][0] == i

    def rod(r, x, y, z):
        return z == 0 and ((x == 8 * r + 2 and -1 - r <= y <= 3 * N + M - r)
                           or (y in (-1, 3 * N + 1) and x in (8 * r + 3, 8 * r + 4))
                           or (arm(r, y) and x - 8 * r in (0, 1, 3, 4))
                           or (not F[r] and y == -1 and x - 8 * r in (5, 6)))

    def plate(i, x, y, z):
        if not (y == 3 * i + 1 and -1 - i <= x <= 8 * M and -1 <= z <= 3 + N - i):
            return False
        r, c = x // 8, x % 8
        ok = 0 <= r < M
        named = ok and any(stop(r, k, i) for k in range(3))
        return (x < 0 or x == 8 * M or z == -1 or z >= 2 or c >= 6
                or ((c <= 1 or c >= 4) and not named)
                or (c == 0 and z == 0 and ok and stop(r, 0, i))
                or (c == 5 and z == 0 and ok and stop(r, 1, i))
                or (c in (0, 5) and z == 1 and ok and stop(r, 2, i)))

    grid = list(itertools.product(X, Y, Z))
    H = {c for c in grid if hollow(*c)}
    parts = [frozenset(c for c in grid if plate(i, *c)) for i in range(N)]
    parts += [frozenset(c for c in grid if rod(r, *c)) for r in range(M)]
    return H, parts

# ------------------------------------------------------------- whole arrangements

def moved(s, d):
    return {(x + d[0], y + d[1], z + d[2]) for x, y, z in s}

def whole_places(H, s):
    """All whole shifts that put the part into the hollow."""
    a = min(s)
    out = []
    for c in H:
        d = (c[0] - a[0], c[1] - a[1], c[2] - a[2])
        if all((x + d[0], y + d[1], z + d[2]) in H for x, y, z in s):
            out.append(d)
    return sorted(out)

def arrangements(H, parts):
    places = [whole_places(H, s) for s in parts]
    cubes = [{d: moved(s, d) for d in pl} for s, pl in zip(parts, places)]
    clash = set()
    for p, q in itertools.combinations(range(len(parts)), 2):
        for d in places[p]:
            for e in places[q]:
                if cubes[p][d] & cubes[q][e]:
                    clash.add((p, d, q, e))
    legal = []
    def grow(a):
        q = len(a)
        if q == len(parts):
            legal.append(tuple(a)); return
        for e in places[q]:
            if all((p, a[p], q, e) not in clash for p in range(q)):
                grow(a + [e])
    grow([])
    return places, legal

# ------------------------------------------------------------- the space of all arrangements

def flat(a):
    return tuple(x for d in a for x in d)

def axis_cells(ids, low):
    """Chains of nonempty disjoint blocks on one axis, as ordered tuples of frozensets."""
    out = [()]
    def grow(chain, rest):
        for k in range(1, len(rest) + 1):
            for b in itertools.combinations(rest, k):
                c = chain + (frozenset(b),)
                out.append(c)
                grow(c, [i for i in rest if i not in b])
    grow((), list(ids))
    return out

def full_space(legal, parts_n, dim=3):
    """All cells whose corners are legal. A cell is a whole corner and a chain of blocks for every
    axis. The corners on one axis are corner + first k blocks. Returned by corners as a set."""
    L = set(map(flat, legal))
    chains = {}
    if not L:
        return []
    # only parts that have two whole places one apart on an axis can take part in a cell
    vary = []
    for x in range(dim):
        ids = [p for p in range(parts_n) if len({v[dim * p + x] for v in L}) > 1]
        vary.append(axis_cells(ids, 0))
    cells = []
    def corners(v, cs):
        pts = [v]
        for x, chain in enumerate(cs):
            new = []
            for w in pts:
                w = list(w); new.append(tuple(w))
                for b in chain:
                    for p in b: w[dim * p + x] += 1
                    new.append(tuple(w))
            pts = new
        return pts
    for v in L:
        for cs in itertools.product(*vary):
            if all(w in L for w in corners(v, cs)):
                cells.append((v, cs))
    return cells, corners

def boundary(cell, dim=3):
    """Signed faces of a product of simplices."""
    v, cs = cell
    out, sign = [], 1
    for x, chain in enumerate(cs):
        n = len(chain)
        for k in range(n + 1 if n else 0):
            s = sign * (-1) ** k
            if k == 0:
                w = list(v)
                for p in chain[0]: w[dim * p + x] += 1
                f = (tuple(w), cs[:x] + (chain[1:],) + cs[x + 1:])
            elif k == n:
                f = (v, cs[:x] + (chain[:-1],) + cs[x + 1:])
            else:
                f = (v, cs[:x] + (chain[:k - 1] + (chain[k - 1] | chain[k],) + chain[k + 1:],) + cs[x + 1:])
            out.append((f, s))
        sign *= (-1) ** n
    return out

def cell_dim(cell):
    return sum(map(len, cell[1]))

# ------------------------------------------------------------- homology and loops

def rank_mod(rows, p=1000003):
    """Rank of sparse rows over a prime field."""
    piv, r = {}, 0
    for row in rows:
        row = {k: v % p for k, v in row.items() if v % p}
        while row:
            k = min(row)
            if k not in piv:
                inv = pow(row[k], p - 2, p)
                piv[k] = {j: v * inv % p for j, v in row.items()}
                r += 1
                break
            f = row[k]
            for j, v in piv[k].items():
                w = (row.get(j, 0) - f * v) % p
                if w: row[j] = w
                else: row.pop(j, None)
    return r

def betti(cells, bd, dim):
    by = defaultdict(list)
    for c in cells: by[dim(c)].append(c)
    top = max(by) if by else -1
    rk = {0: 0}
    for d in range(1, top + 1):
        rows = []
        for c in by[d]:
            row = defaultdict(int)
            for f, s in bd(c): row[f] += s
            rows.append(dict(row))
        keys = {k for row in rows for k in row}
        num = {k: i for i, k in enumerate(sorted(keys, key=repr))}
        rk[d] = rank_mod([{num[k]: v for k, v in row.items()} for row in rows])
    rk[top + 1] = 0
    return [len(by[d]) - rk[d] - rk[d + 1] for d in range(top + 1)]

def loop_group(vertices, edges, faces):
    """Presentation of the group of loops, simplified. `edges` are pairs, `faces` are closed lists
    of corners. Returns for each connected part (generators left, relations left)."""
    parent = {v: v for v in vertices}
    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]; v = parent[v]
        return v
    tree = set()
    for e in edges:
        a, b = map(find, e)
        if a != b: parent[a] = b; tree.add(e)
    gen = {e: i + 1 for i, e in enumerate(e for e in edges if e not in tree)}
    def letter(a, b):
        if (a, b) in gen: return gen[a, b]
        if (b, a) in gen: return -gen[b, a]
        return 0
    def cut(w):
        out = []
        for g in w:
            if out and out[-1] == -g: out.pop()
            else: out.append(g)
        while len(out) > 1 and out[0] == -out[-1]: out = out[1:-1]
        return out
    rel = []
    home = {}
    for e, g in gen.items(): home[g] = find(e[0])
    for f in faces:
        w = cut([g for g in (letter(f[i], f[(i + 1) % len(f)]) for i in range(len(f))) if g])
        if w: rel.append(w)
    alive = set(gen.values())
    while True:
        pick = None
        for w in rel:
            for g in set(map(abs, w)):
                if sum(abs(h) == g for h in w) == 1 and (pick is None or len(w) < len(pick[0])):
                    pick = (w, g)
            if pick and len(pick[0]) <= 2: break
        if not pick: break
        w, g = pick
        i = [abs(h) for h in w].index(g)
        rest = w[i + 1:] + w[:i]            # g^e rest = 1, so g^e = rest^-1
        val = [-h for h in reversed(rest)]
        if w[i] < 0: val = [-h for h in reversed(val)]
        inv = [-h for h in reversed(val)]
        new = []
        for u in rel:
            if u is w: continue
            v = []
            for h in u: v += val if h == g else inv if h == -g else [h]
            v = cut(v)
            if v: new.append(v)
        rel = new
        alive.discard(g)
    out = defaultdict(lambda: [0, 0])
    for v in vertices: out[find(v)]
    for g in alive: out[home[g]][0] += 1
    for w in rel: out[home[abs(w[0])]][1] += 1
    return sorted(map(tuple, out.values()))

def space_loops(cells, corners):
    V = [c[0] for c in cells if cell_dim(c) == 0]
    E, T = [], []
    for c in cells:
        d = cell_dim(c)
        if d == 1: E.append(tuple(corners(*c)))
        if d == 2:
            p = corners(*c)
            T.append(p if len(p) == 3 else [p[0], p[1], p[3], p[2]])
    return loop_group(V, E, T)

# ------------------------------------------------------------- the puzzle in logic

def meets(F, s):
    return all(any(s[i] == b for i, b in c) for c in F)

def puzzle(N, F):
    return [s for s in itertools.product((0, 1), repeat=N) if meets(F, s)]

def cube_cells(R):
    """All cubes whose corners are legal, as words in 0, 1, *."""
    R = set(R)
    N = len(next(iter(R))) if R else 0
    return [w for w in itertools.product((0, 1, '*'), repeat=N)
            if all(c in R for c in itertools.product(*[(0, 1) if x == '*' else (x,) for x in w]))]

def cube_boundary(w):
    out, s = [], 1
    for i, x in enumerate(w):
        if x == '*':
            out += [(w[:i] + (1,) + w[i + 1:], s), (w[:i] + (0,) + w[i + 1:], -s)]
            s = -s
    return out

def cube_loops(R, squares=True):
    cells = cube_cells(R)
    E, T = [], []
    for w in cells:
        st = [i for i, x in enumerate(w) if x == '*']
        def at(*bits):
            v = list(w)
            for i, b in zip(st, bits): v[i] = b
            return tuple(v)
        if len(st) == 1: E.append((at(0), at(1)))
        if len(st) == 2 and squares: T.append([at(0, 0), at(1, 0), at(1, 1), at(0, 1)])
    return loop_group(list(R), E, T)

# ------------------------------------------------------------- continuous motion, cell by cell

def thirds_ok(H, parts, reach=1):
    """Every open cell of one or two parts has a point whose coordinates are thirds. At each such
    point the solids are compared with exact numbers. Returns how many points were tried. The
    claim is: a point is legal exactly when all corners of its cell are legal."""
    tried = 0
    W = range(-3 * reach, 3 * (reach + 1) + 1)
    def touches(s, u, t, v):
        """Do open cubes of s shifted by u/3 and of t shifted by v/3 overlap?"""
        d = [u[i] - v[i] for i in range(3)]
        near = [[k for k in range(-4, 5) if abs(3 * k + d[i]) < 3] for i in range(3)]
        return any((x + i, y + j, z + k) in t for x, y, z in s
                   for i in near[0] for j in near[1] for k in near[2])
    def inside(s, u):
        span = [[u[i] // 3] + ([u[i] // 3 + 1] if u[i] % 3 else []) for i in range(3)]
        return all((x + i, y + j, z + k) in H for x, y, z in s
                   for i in span[0] for j in span[1] for k in span[2])
    def corners(us):
        """Corners of the smallest cell that holds the point (all parts at once)."""
        opts = []
        for x in range(3):
            fr = sorted({u[x] % 3 for u in us if u[x] % 3}, reverse=True)
            opts.append([tuple(u[x] // 3 + (1 if u[x] % 3 and u[x] % 3 >= cut else 0) for u in us)
                         for cut in [3] + fr])
        for pick in itertools.product(*opts):
            yield [tuple(pick[x][p] for x in range(3)) for p in range(len(us))]
    good = []
    for s in parts:
        ok = []
        for u in itertools.product(W, repeat=3):
            tried += 1
            real = inside(s, u)
            whole = all(inside(s, tuple(3 * c for c in w[0])) for w in corners([u]))
            assert real == whole, (u, real, whole)
            if real: ok.append(u)
        good.append(ok)
    for p, q in itertools.combinations(range(len(parts)), 2):
        s, t = parts[p], parts[q]
        for u in good[p]:
            for v in good[q]:
                tried += 1
                real = not touches(s, u, t, v)
                whole = all(not touches(s, tuple(3 * c for c in a), t, tuple(3 * c for c in b))
                            for a, b in corners([u, v]))
                assert real == whole, (p, q, u, v, real, whole)
    return tried

# ------------------------------------------------------------- what a play shows

def shown_graph(R, vis):
    V = sorted({tuple(s[i] for i in vis) for s in R})
    E = [(a, b) for a, b in itertools.combinations(V, 2) if sum(x != y for x, y in zip(a, b)) == 1]
    return V, E

def connected(pts):
    pts = set(pts)
    if not pts: return False
    todo, seen = [next(iter(pts))], set()
    while todo:
        a = todo.pop()
        if a in seen: continue
        seen.add(a)
        todo += [b for b in pts if sum(x != y for x, y in zip(a, b)) == 1]
    return seen == pts

def same_puzzle(R, vis):
    """The hypothesis `SamePuzzle` of `rules_box`, for the puzzle that the visible plates show:
    over each shown position the settings are joined, and neighbours share a setting."""
    V, E = shown_graph(R, vis)
    hid = [i for i in range(len(R[0])) if i not in vis]
    over = {v: {tuple(s[i] for i in hid) for s in R if tuple(s[i] for i in vis) == v} for v in V}
    return all(connected(over[v]) for v in V) and all(over[a] & over[b] for a, b in E)

def verdict(R, vis):
    """(two orders differ, idle loop against squares, sentence of the note)."""
    V, E = shown_graph(R, vis)
    loops = sum(g for g, _ in cube_loops(R))
    assert all(r == 0 for _, r in cube_loops(R))
    swap = any(w.count('*') == 2 and all(w[i] != '*' or i in vis for i in range(len(w)))
               for w in cube_cells(R))
    graph = sum(g for g, _ in loop_group(V, E, []))
    squares = sum(g for g, _ in cube_loops(V)) if V[0] else 0
    return swap, loops > squares, (not swap) and loops == graph

def sets_of_rules(N, M):
    lits = [(i, b) for i in range(N) for b in (0, 1)]
    cl = [c for k in range(1, 4) for c in itertools.combinations(lits, k)]
    return itertools.combinations_with_replacement(cl, M)

# ------------------------------------------------------------- poorer lists of small changes

def poor(L, n, same_part=True, groups=False, triangles=True):
    """Loops when only some small changes are allowed. Steps of one part, or of groups."""
    L = list(map(flat, L)); S = set(L); E, T = [], []
    add = lambda v, K: tuple(x + (i in K) for i, x in enumerate(v))
    k = len(L[0])
    steps = [frozenset([i]) for i in range(k)]
    if groups:
        steps = [frozenset(3 * p + x for p in c) for x in range(3)
                 for r in range(1, n + 1) for c in itertools.combinations(range(n), r)]
    for v in L:
        for s in steps:
            if add(v, s) in S: E.append((v, add(v, s)))
        for s, t in itertools.combinations(steps, 2):
            if s & t or (not same_part and {i // 3 for i in s} & {i // 3 for i in t}): continue
            q = [v, add(v, s), add(v, s | t), add(v, t)]
            if all(c in S for c in q): T.append(q)
            if groups and triangles and s | t in steps:
                for m in (s, t):
                    q = [v, add(v, m), add(v, s | t)]
                    if all(c in S for c in q): T.append(q)
    return loop_group(L, E, T)

# ------------------------------------------------------------- the checks

def report(N, F):
    H, parts = solids(N, F)
    places, L = arrangements(H, parts)
    for i, p in enumerate(places):
        if i < N: assert p == [(0, 0, 0), (0, 1, 0)]
        elif F[i - N]: assert p == [(0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 0, 1)]
        else: assert p == []
    R = puzzle(N, F)
    assert sorted({tuple(d[1] for d in a[:N]) for a in L}) == R
    if not L: return None
    cells, cor = full_space(L, len(parts))
    g = space_loops(cells, cor)
    assert g == cube_loops(R), (N, F)
    if len(cells) < 400:
        trim = lambda b: b[:max(i + 1 for i, x in enumerate(b) if x)]
        assert trim(betti(cells, boundary, cell_dim)) == \
            trim(betti(cube_cells(R), cube_boundary, lambda w: w.count('*')))
    return g

def main(everything=False):
    a, b, c = 0, 1, 2
    hexagon = [((a, 1), (b, 1), (c, 1)), ((a, 0), (b, 0), (c, 0))]
    samples = [(2, []), (1, [((a, 1),)]), (1, [((a, 1), (a, 0))]), (2, [((a, 1), (b, 0))]),
               (2, [((a, 1),), ((b, 0), (a, 0))]), (3, hexagon)]
    for N, F in samples:
        print('continuous positions agree with whole corners:', N, 'plates', len(F), 'rods',
              thirds_ok(*solids(N, F)), 'points')
    import random
    random.seed(3)
    pts = 0
    for _ in range(12):
        cube = list(itertools.product(range(4), range(3), range(2)))
        H = set(random.sample(cube, 21))
        parts = [frozenset(random.sample(cube, random.randint(1, 3))) for _ in range(2)]
        pts += thirds_ok(H, parts)
    print('the same for 12 random pairs of cube solids in random hollows:', pts, 'points')
    n = 0
    for N in (1, 2, 3):
        lits = [(i, v) for i in range(N) for v in (0, 1)]
        for k in range(4):
            for cl in itertools.product(lits, repeat=k):
                report(N, [cl]); n += 1
        two = list(sets_of_rules(N, 2))
        for F in two if everything or N < 3 else two[::60] + [tuple(hexagon)]:
            report(N, list(F)); n += 1
    print('boxes whose space has exactly the loops of their rules:', n)

    first = {}
    for N in (1, 2, 3):
        for M in (0, 1, 2):
            for F in sets_of_rules(N, M):
                R = puzzle(N, F)
                if not R: continue
                for k in range(N + 1):
                    for vis in itertools.combinations(range(N), k):
                        if not same_puzzle(R, vis): continue
                        swap, idle, good = verdict(R, vis)
                        V = shown_graph(R, vis)[0]
                        sq = any(w.count('*') == 2 for w in cube_cells(V)) if k else False
                        for name, hit in (('two orders are one play', swap), ('idle loop', idle),
                                          ('idle loop, one plate shown', idle and k == 1),
                                          ('sentence true although a square is legal', good and sq)):
                            if hit: first.setdefault(name, []).append((N, M, F, vis))
                        if k == N: assert good == (not sq)
    for name, l in first.items():
        print(name + ':', 'fewest plates and rods', l[0][:2], 'rules', l[0][2], 'shown', l[0][3],
              '| box sizes', sorted({x[:2] for x in l}))
    assert first['two orders are one play'][0][:2] == (2, 0)
    assert all(first[k][0][:2] == (3, 2) for k in first if k != 'two orders are one play')

    L = arrangements(*solids(1, [((a, 1),)]))[1]
    print('one plate, one rod. loops with squares of one part:', poor(L, 2),
          'without:', poor(L, 2, same_part=False))
    assert poor(L, 2) == [(0, 0)] and poor(L, 2, same_part=False) == [(1, 0)]
    L = arrangements(*solids(2, []))[1]
    print('two plates, no rod, pushes of groups. with triangles:', poor(L, 2, groups=True),
          'without:', poor(L, 2, groups=True, triangles=False))
    assert poor(L, 2, groups=True) == [(0, 0)]
    assert poor(L, 2, groups=True, triangles=False) == [(1, 0)]
    for N, F in samples:
        H, P = solids(N, F); L = arrangements(H, P)[1]; n = len(P)
        assert poor(L, n) == poor(L, n, groups=True) == space_loops(*full_space(L, n))
    print('steps of one part with all squares have the loops of the whole space in the samples')

if __name__ == '__main__':
    main('all' in sys.argv[1:])
