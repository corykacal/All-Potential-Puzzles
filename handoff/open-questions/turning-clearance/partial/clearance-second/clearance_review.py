"""Second, independent checks of research/universal/clearance_critical.md.

    python -B lab/clearance_review.py

Nothing is imported from clearance_critical.py. The methods are different on purpose:
* kit: count the sets of bars that fit in a row while the gap grows, and watch the count,
* reached: build a legal position of all 11 bars for every listed gap,
* shapes: homology of the position space from its triangulation by whole places,
* cubes: trimmed solids compared with the rule for pairs of cubes, then Euler numbers,
* turning: the linear test for two turned boxes in space, against the signed distance.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
import random

import numpy as np

ACROSS = [2, 1, 1, 3, 3, 1, 1, 1, 2, 1, 1]   # cells along x of the bars A to K
DOWN = [1, 2, 3, 1, 1, 3, 2, 2, 1, 2, 2]     # cells along y


# ---- The kit ------------------------------------------------------------------

def kit_values(pitch=18, room=6, upto=6, steps=1000):
    """Gaps at which the number of sets that fit in a row changes. Found by bisection, in mm."""
    found = {}
    for name, cells in (("across", ACROSS), ("down", DOWN)):
        picks = np.array(list(product((0, 1), repeat=11)))
        c, k = picks @ np.array(cells), picks.sum(1)
        count = lambda g: int((c*pitch-k*g <= room*pitch+1e-12).sum())
        grid = [upto*i/steps for i in range(steps+1)]
        for a, b in zip(grid, grid[1:]):
            if count(a) != count(b):
                lo, hi = a, b
                while hi-lo > 1e-11:
                    m = (lo+hi)/2
                    lo, hi = (m, hi) if count(m) == count(a) else (lo, m)
                found.setdefault(round(hi, 6), []).append((name, count(b)-count(a)))
    return found


def overlap(p, a, q, b):
    return all(p[i] < q[i]+b[i] and q[i] < p[i]+a[i] for i in (0, 1))


def pack(sizes, room, placed):
    """Backtracking: put every missing bar at a corner made by walls and placed bars."""
    todo = [i for i in range(len(sizes)) if i not in placed]
    if not todo:
        return placed
    i = max(todo, key=lambda j: sizes[j][0]*sizes[j][1])
    xs = sorted({F(0)} | {p[0]+sizes[j][0] for j, p in placed.items()})
    ys = sorted({F(0)} | {p[1]+sizes[j][1] for j, p in placed.items()})
    for y in ys:
        for x in xs:
            if x+sizes[i][0] <= room and y+sizes[i][1] <= room and not any(
                    overlap((x, y), sizes[i], q, sizes[j]) for j, q in placed.items()):
                done = pack(sizes, room, {**placed, i: (x, y)})
                if done:
                    return done
    return None


def reached(gap, axis, count, cells, pitch=18, room=6):
    """A legal place for all bars in which `count` bars with `cells` cells fill a row exactly."""
    sizes = [(pitch*a-gap, pitch*b-gap) for a, b in zip(ACROSS, DOWN)]
    along = (ACROSS, DOWN)[axis]
    for row in combinations(range(11), count):
        if sum(along[i] for i in row) != cells:
            continue
        placed, at = {}, F(0)
        for i in row:
            placed[i] = (at, F(0)) if axis == 0 else (F(0), at)
            at += sizes[i][axis]
        assert at == pitch*room
        done = pack(sizes, F(pitch*room), placed)
        if done:
            assert not any(overlap(done[i], sizes[i], done[j], sizes[j]) for i, j in combinations(range(11), 2))
            return done
    return None


# ---- Homology from whole places ---------------------------------------------------

def chains(dim):
    """All chains 0 = v0 < v1 < ... <= (1,...,1) of corners of a cube, as lists of 0/1 rows."""
    out, todo = [], [[(0,)*dim]]
    while todo:
        c = todo.pop()
        out.append(c)
        free = [i for i in range(dim) if not c[-1][i]]
        for n in range(1, len(free)+1):
            for s in combinations(free, n):
                todo.append(c+[tuple(1 if i in s else x for i, x in enumerate(c[-1]))])
    return out


def simplices(legal, ranges):
    """Simplices of the Kuhn triangulation whose barycenter is legal, by dimension."""
    dim, level = len(ranges), {}
    base = np.array(list(product(*[range(r+1) for r in ranges])))
    top = np.array(ranges)
    for c in chains(dim):
        steps = np.array(c)
        inside = (base+steps[-1] <= top).all(1)
        b = base[inside]
        good = b[legal(b*len(c)+steps.sum(0), len(c))]
        if len(good):
            level.setdefault(len(c)-1, []).extend(tuple(map(tuple, v+steps)) for v in good.tolist())
    return level


def betti(level):
    top, ranks = max(level, default=-1), {}
    for d in range(1, top+1):
        index = {s: i for i, s in enumerate(level[d-1])}
        pivots, rank = {}, 0
        for s in level[d]:
            col = 0
            for i in range(d+1):
                col ^= 1 << index[s[:i]+s[i+1:]]
            while col:
                h = col.bit_length()
                if h not in pivots:
                    pivots[h] = col
                    rank += 1
                    break
                col ^= pivots[h]
        ranks[d] = rank
    out = [len(level[d])-ranks.get(d, 0)-ranks.get(d+1, 0) for d in range(top+1)]
    while out and not out[-1]:
        out.pop()
    return out


def block_legal(blocks):
    n = len(blocks)

    def legal(at, scale):
        ok = np.ones(len(at), bool)
        for i, j in combinations(range(n), 2):
            apart = np.zeros(len(at), bool)
            for a in (0, 1):
                d = at[:, 2*j+a]-at[:, 2*i+a]
                apart |= (d >= blocks[i][a]*scale) | (-d >= blocks[j][a]*scale)
            ok &= apart
        return ok
    return legal


def shape_by_places(blocks, room):
    ranges = [room[a]-b[a] for b in blocks for a in (0, 1)]
    return [] if min(ranges) < 0 else betti(simplices(block_legal(blocks), ranges))


def shape_by_patterns(blocks, room):
    """The complex of Theorem 5, written again: one cell for every set of demands that can be met."""
    pairs = list(combinations(range(len(blocks)), 2))

    def fits(signs, a):
        n = len(blocks)
        best = [0]*n
        for _ in range(n+1):
            for s, (i, j) in zip(signs, pairs):
                if s:
                    u, v = (i, j) if s > 0 else (j, i)
                    best[v] = max(best[v], best[u]+blocks[u][a])
        once = list(best)
        for s, (i, j) in zip(signs, pairs):
            if s:
                u, v = (i, j) if s > 0 else (j, i)
                if once[v] < once[u]+blocks[u][a]:
                    return False
        return all(best[i]+blocks[i][a] <= room[a] for i in range(n))
    good = [{s for s in product((0, 1, -1), repeat=len(pairs)) if fits(s, a)} for a in (0, 1)]
    cells = [c for x in good[0] for y in good[1] if all(a or b for a, b in zip(x, y)) for c in [tuple(zip(x, y))]]
    level = {}
    for c in cells:
        level.setdefault(sum(1 for a, b in c if a and b), []).append(c)
    top, ranks = max(level, default=-1), {}
    for d in range(1, top+1):
        index = {c: i for i, c in enumerate(level[d-1])}
        m, rank = {}, 0
        for c in level[d]:
            col = 0
            for i, (a, b) in enumerate(c):
                if a and b:
                    col ^= 1 << index[c[:i]+((a, 0),)+c[i+1:]]
                    col ^= 1 << index[c[:i]+((0, b),)+c[i+1:]]
            while col:
                h = col.bit_length()
                if h not in m:
                    m[h] = col
                    rank += 1
                    break
                col ^= m[h]
        ranks[d] = rank
    out = [len(level[d])-ranks.get(d, 0)-ranks.get(d+1, 0) for d in range(top+1)]
    while out and not out[-1]:
        out.pop()
    return out


# ---- Parts made of squares, trimmed ---------------------------------------------------

def polyomino(rng, n):
    cells = {(0, 0)}
    while len(cells) < n:
        x, y = rng.choice(sorted(cells))
        dx, dy = rng.choice([(1, 0), (-1, 0), (0, 1), (0, -1)])
        cells.add((x+dx, y+dy))
    low = [min(c[a] for c in cells) for a in (0, 1)]
    return sorted((x-low[0], y-low[1]) for x, y in cells)


def solid(cells, trim, at, grid):
    """Inside of the trimmed part as a picture, `grid` points per cell. Sizes are in points."""
    full = np.zeros((7*grid, 7*grid), bool)
    for x, y in cells:
        full[(x+1)*grid:(x+2)*grid, (y+1)*grid:(y+2)*grid] = True
    out = full.copy()
    for dx in range(-trim, trim+1):
        for dy in range(-trim, trim+1):
            out &= np.roll(np.roll(full, dx, 0), dy, 1)
    return np.roll(np.roll(out, at[0], 0), at[1], 1)


def pairs_apart(a, b, d, unit, gap):
    return all(any(abs((q[i]-p[i])*unit+d[i]) >= unit-gap for i in (0, 1)) for p in a for q in b)


def euler(parts, walls, room, units, gap):
    """Pieces and Euler number of the position space of trimmed parts. `units` per cell."""
    sizes = [[max(c[a] for c in p)+1 for a in (0, 1)] for p in parts]
    # A wall may be entered up to the gap. So the places run from -gap to room-size+gap.
    ranges = [(room[a]-s[a])*units+2*gap for s in sizes for a in (0, 1)]

    def legal(at, scale):
        ok = np.ones(len(at), bool)
        at = at-gap*scale
        def add(d, p, q):
            nonlocal ok
            for c in p:
                for e in q:
                    ok &= (np.abs(d[:, 0]+(e[0]-c[0])*units*scale) >= (units-gap)*scale) | \
                          (np.abs(d[:, 1]+(e[1]-c[1])*units*scale) >= (units-gap)*scale)
        for i in range(len(parts)):
            if walls:
                add(-at[:, 2*i:2*i+2], parts[i], walls)
            for j in range(i):
                add(at[:, 2*j:2*j+2]-at[:, 2*i:2*i+2], parts[i], parts[j])
        return ok
    base = np.array(list(product(*[range(r+1) for r in ranges])))
    top, chi = np.array(ranges), 0
    size = np.array([r+1 for r in ranges])
    code = np.ones(len(size), np.int64)
    for i in range(len(size)-2, -1, -1):
        code[i] = code[i+1]*size[i+1]
    links = []
    good0 = legal(base, 1)
    for c in chains(len(ranges)):
        s = np.array(c)
        b = base[(base+s[-1] <= top).all(1)]
        g = b[legal(b*len(c)+s.sum(0), len(c))]
        chi += (-1)**(len(c)-1)*len(g)
        if len(c) == 2:
            links.append(np.stack([g @ code, (g+s[1]) @ code], 1))
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import connected_components
    e = np.concatenate(links)
    n = len(base)
    _, lab = connected_components(coo_matrix((np.ones(len(e)), (e[:, 0], e[:, 1])), (n, n)), directed=False)
    return len(set(lab[good0].tolist())), chi


# ---- Two turned boxes in space -----------------------------------------------------------

def rotation(w):
    a = np.linalg.norm(w)
    if a < 1e-15:
        return np.eye(3)
    k = np.array([[0, -w[2], w[1]], [w[2], 0, -w[0]], [-w[1], w[0], 0]])/a
    return np.eye(3)+np.sin(a)*k+(1-np.cos(a))*k@k


def separation(c, R, h, d, S, e):
    """Largest separation of two boxes over the 15 directions, and the directions themselves.
    When the boxes overlap this is the signed distance. When they are apart it is at most that."""
    axes = [R[:, i] for i in range(3)]+[S[:, i] for i in range(3)]
    axes += [np.cross(R[:, i], S[:, j]) for i in range(3) for j in range(3)]
    best, all_ = -1e9, []
    for n in axes:
        l = np.linalg.norm(n)
        if l < 1e-9:
            continue
        n = n/l
        for s in (1, -1):
            g = s*n@(d-c)-np.abs(R.T@n)@h-np.abs(S.T@n)@e
            all_.append((g, s*n))
            best = max(best, g)
    return best, all_


def turned_boxes(rng, trials):
    """Move along directions that pass the linear test, from nearby overlapping poses."""
    tested, kinds = 0, set()
    for _ in range(trials):
        h, e = rng.uniform(.3, 2, 3), rng.uniform(.3, 2, 3)
        kind = rng.integers(3)
        R = np.eye(3) if kind == 0 else rotation(rng.normal(size=3))
        S = np.eye(3) if kind < 2 and rng.random() < .7 else rotation(rng.normal(size=3))
        c, d = np.zeros(3), rng.normal(size=3)*3
        if kind == 0:   # make faces or edges line up
            d = np.sign(d)*(h+e)*np.where(rng.random(3) < .5, 1, rng.random(3))
        lo, hi = 0., 20.
        for _ in range(100):
            m = (lo+hi)/2
            lo, hi = (m, hi) if separation(c, R, h, m*d, S, e)[0] < 0 else (lo, m)
        d = hi*d
        best, all_ = separation(c, R, h, d, S, e)
        normals = [n for g, n in all_ if g > best-1e-9]
        # Contact corners: the face of the two boxes in a mean direction. Intersect by sampling corners
        # of the contact as extreme points of a small linear program.
        from scipy.optimize import linprog
        A = np.vstack([R.T, -R.T, S.T, -S.T])
        b = np.concatenate([h+R.T@c, h-R.T@c, e+S.T@d, e-S.T@d])+1e-9
        corners = []
        for _ in range(12):
            r = linprog(rng.normal(size=3), A, b, bounds=[(None, None)]*3)
            if r.status == 0:
                corners.append(r.x)
        if not corners:
            continue
        kinds.add((len(normals), len({tuple(np.round(z, 5)) for z in corners})))
        for _ in range(30):
            v, w, v2, w2 = rng.normal(size=(4, 3))*np.array([[1], [.3], [1], [.3]])
            rate = min(n@(v2+np.cross(w2, z-d)-v-np.cross(w, z-c)) for n in normals for z in corners)
            if rate < .05:
                continue
            tested += 1
            k = 1e-6
            p = [x+k*rng.uniform(-1, 1, 3) for x in (c, np.zeros(3), d, np.zeros(3))]
            p[2] = p[2]-2*k*np.mean(normals, 0)/np.linalg.norm(np.mean(normals, 0))
            pose = lambda t: (p[0]+t*v, rotation(p[1]+t*w)@R, h, p[2]+t*v2, rotation(p[3]+t*w2)@S, e)
            before = separation(*pose(0))[0]
            for t in (1e-7, 1e-6, 1e-5):
                assert separation(*pose(t))[0]-min(before, 1e-5) > .3*rate*t-1e-12 or before > 0, (rate, t)
    return tested, kinds


def main():
    values = kit_values()
    print("Gaps in mm at which the number of bar sets that fit in a row changes:")
    for g in sorted(values):
        print(f"  {g:9.6f}  {values[g]}")
    for g, axis, k, c in [(F(18, 7), 0, 7, 7), (F(3), 0, 6, 7), (F(18, 5), 0, 5, 7), (F(18, 5), 1, 5, 7),
                          (F(9, 2), 0, 4, 7), (F(9, 2), 1, 4, 7), (F(36, 7), 0, 7, 8), (F(6), 0, 3, 7),
                          (F(6), 1, 3, 7), (F(6), 0, 6, 8), (F(6), 1, 6, 8)]:
        done = reached(g, axis, k, c)
        print(f"  gap {float(g):.3f}: {k} bars with {c} cells {'down' if axis else 'across'} fill a row:",
              "position found" if done else "no position found")

    rng, seen = random.Random(11), {}
    for trial in range(60):
        n = 2 if trial < 45 else 3
        room = (rng.randint(2, 4), rng.randint(2, 4)) if n == 2 else (rng.randint(2, 3), 2)
        blocks = [(rng.randint(1, 3 if n == 2 else 2), rng.randint(1, 3 if n == 2 else 2)) for _ in range(n)]
        a, b = shape_by_places(blocks, room), shape_by_patterns(blocks, room)
        assert a == b, (blocks, room, a, b)
        seen[tuple(a)] = seen.get(tuple(a), 0)+1
    print("Homology from whole places equals the complex of Theorem 5 in 60 puzzles:", seen)

    for _ in range(4000):   # trimmed solids against pairs of squares, 8 points per cell
        a, b = polyomino(rng, rng.randint(1, 4)), polyomino(rng, rng.randint(1, 4))
        s, t = rng.choice([(1, 1), (0, 1), (1, 2), (0, 3)])
        d = (rng.randint(-20, 20), rng.randint(-20, 20))
        hit = (solid(a, s, (16, 16), 8)[:56, :56] & solid(b, t, (16+d[0], 16+d[1]), 8)[:56, :56]).any() \
            if max(abs(d[0]), abs(d[1])) <= 16 else None
        if hit is not None:
            assert hit != pairs_apart(a, b, d, 8, s+t), (a, b, d, s, t)
    print("Trimmed parts overlap exactly when two cubes do, 4000 random pairs")

    same = changed = 0
    for _ in range(14):
        room = (rng.randint(2, 3), 2)
        parts = [polyomino(rng, rng.randint(1, 2)) for _ in range(2)]
        if any(max(c[a] for c in p)+1 > room[a] for p in parts for a in (0, 1)):
            continue
        walls = [(rng.randrange(room[0]), rng.randrange(room[1]))] if room[0] == 3 else []
        ideal = euler(parts, walls, room, 1, 0)
        assert euler(parts, walls, room, 4, 1) == ideal, (parts, walls, room)
        same += 1
        changed += euler(parts, walls, room, 2, 1) != ideal
    print(f"Gap 1/4 with two parts keeps pieces and Euler number in {same} puzzles. Gap 1/2 changes {changed}.")
    print("Turned boxes in space, directions tested and contact kinds:", *turned_boxes(np.random.default_rng(3), 250))


if __name__ == "__main__":
    main()
