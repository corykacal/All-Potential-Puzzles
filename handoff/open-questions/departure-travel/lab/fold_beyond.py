"""Finite models for research/travel/fold_beyond.md: a turning arm under a low bridge at large budgets."""
from collections import deque
from heapq import heappop, heappush
from itertools import combinations, product
from math import acos, asin, cos, pi, sin, sqrt


def drop(lengths, pose):
    return sum(l * (1 - cos(t)) for l, t in zip(lengths, pose))


def least_drop(lengths, b):
    """Least lowering when total bend b < pi is shared by all links. Uses the two branches of the note."""
    if len(lengths) == 1:
        return lengths[0] * (1 - cos(b))
    short = min(lengths)
    rest = list(lengths)
    rest.remove(short)
    turn = sum(asin(short / l) for l in lengths)
    past = b > turn

    def total(h):
        last = asin(h / short)
        return (pi - last if past else last) + sum(asin(h / l) for l in rest)

    lo, hi = 0.0, short
    for _ in range(100):
        h = (lo + hi) / 2
        if (total(h) > b) == past:
            lo = h
        else:
            hi = h
    h = (lo + hi) / 2
    root = sqrt(max(0.0, short * short - h * h))
    return short + (root if past else -root) + sum(l - sqrt(l * l - h * h) for l in rest)


def kept_faces(lengths, a, b):
    """Signed faces that are clear throughout at half budget b."""
    n = len(lengths)
    return [tuple(s * (i + 1) for i, s in zip(part, signs))
            for k in range(1, n + 1) for part in combinations(range(n), k)
            if least_drop([lengths[i] for i in part], b) >= a
            for signs in product((1, -1), repeat=k)]


def components(items, touching):
    parent = {v: v for v in items}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for v in items:
        for w in touching(v):
            if w in parent:
                parent[find(v)] = find(w)
    return len({find(v) for v in items})


def sphere_components(lengths, a, b, size):
    """Components of the clear and the blocked directions of three links, on a grid of the octahedron."""
    grid = [p for p in product(range(-size, size + 1), repeat=3) if sum(map(abs, p)) == size]
    clear = {p for p in grid if drop(lengths, [b * c / size for c in p]) >= a}
    steps = [s for s in product((-1, 0, 1), repeat=3) if any(s)]
    near = lambda p: [q for s in steps for q in [tuple(x + y for x, y in zip(p, s))]
                      if sum(map(abs, q)) == size]
    return components(clear, near), components(set(grid) - clear, near)


def word_price(word, end, period, s, C):
    """Twice the excess half budget of a reduced word of gaps, with final pose end * period."""
    low = [period * g + s for g in word]
    high = [period * (g + 1) - s for g in word]
    spots = sorted({0, end * period, *low, *high})
    cost = {t: abs(t) for t in spots}
    for lo, hi in zip(low, high):
        here = {t: c for t, c in cost.items() if lo <= t <= hi}
        cost = {t: min(c + abs(t - u) for u, c in here.items()) for t in spots}
    return cost[end * period] + 2 * C * (len(word) - 1)


def words_by_formula(period, s, C, limit, reach):
    found = {}
    layer = [(g,) for g in range(-reach, reach)]
    while layer:
        alive = []
        for word in layer:
            least = min(word_price(word, end, period, s, C) for end in range(-reach, reach + 1))
            if least > limit:
                continue
            alive.append(word)
            if len(word) % 2:
                for end in range(-reach, reach + 1):
                    price = word_price(word, end, period, s, C)
                    if price <= limit:
                        found[word, end] = price
        layer = [w + (g,) for w in alive for g in range(-reach, reach) if g != w[-1]]
    return found


def words_by_search(period, s, C, limit, reach):
    """Shortest grid path in every homotopy class, found without the formula."""
    D = C + 1
    top = reach * period
    start = (-D, 0, ())
    best = {start: 0}
    heap = [(0, start)]
    found = {}
    while heap:
        cost, state = heappop(heap)
        if best[state] < cost:
            continue
        x, t, word = state
        if x == D and t % period == 0:
            found[tuple(g for g, _ in word), t // period] = cost - 2 * D
        for dx, dt in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            y, u = x + dx, t + dt
            if abs(y) > D or abs(u) > top or abs(y) < C and not s <= u % period <= period - s:
                continue
            new = word
            if {x, y} == {0, 1}:
                g = u // period
                new = word[:-1] if word and word[-1] == (g, -dx) else word + ((g, dx),)
            nxt = (y, u, new)
            if cost + 1 - 2 * D <= limit and cost + 1 < best.get(nxt, limit + 2 * D + 1):
                best[nxt] = cost + 1
                heappush(heap, (cost + 1, nxt))
    return found


def turning(word):
    """Half of the total turning of a list of poses, starting and ending upright."""
    rows = [(0,) * len(word[0]), *word, (0,) * len(word[0])]
    return sum(abs(p - q) for u, v in zip(rows, rows[1:]) for p, q in zip(u, v)) / 2


def return_collapse(last, a, size, factor):
    """Two links with lengths 1 and last, three passes, turning at most factor times the least bend.

    Poses run over `size` directions. Returns the number of simplices that a greedy collapse cannot
    remove, by dimension, relative to the triples in which two consecutive poses agree."""
    least = acos(1 - a)
    poses, rays = [], []
    for i in range(size):
        q, r = divmod(4 * i, size)
        f = r / size
        ray = ((1 - f, f), (-f, 1 - f), (f - 1, -f), (f, f - 1))[q]
        lo, hi = 0.0, pi
        for _ in range(60):
            mid = (lo + hi) / 2
            if drop((1, last), (mid * ray[0], mid * ray[1])) >= a:
                hi = mid
            else:
                lo = mid
        rays.append(ray)
        poses.append((hi * ray[0], hi * ray[1]))

    def value(i, j, k):
        u, v, w = poses[i], poses[j], poses[k]
        scales = [1.0]
        for q in (0, 1):
            for p in (u, w):
                if abs(v[q]) > 1e-12 and p[q] / v[q] > 1:
                    scales.append(p[q] / v[q])
        return min(turning((u, (r * v[0], r * v[1]), w)) for r in scales)

    limit = factor * least + 1e-9
    good = {t for t in product(range(size), repeat=3) if value(*t) <= limit}
    chains = [()]
    for c in ((m,) for m in range(1, 8)):
        chains.append(c)
        for m in range(c[0] + 1, 8):
            if m & c[0] == c[0]:
                chains.append(c + (m,))
                chains.extend(c + (m, k) for k in range(m + 1, 8) if k & m == m)

    def step(v, mask):
        return tuple((c + (mask >> q & 1)) % size for q, c in enumerate(v))

    cells, fixed = set(), set()
    for v in product(range(size), repeat=3):
        for chain in chains:
            bits = [(m & 1, m >> 1 & 1, m >> 2 & 1) for m in chain]
            if (v[0] == v[1] and all(x == y for x, y, _ in bits)
                    or v[1] == v[2] and all(y == z for _, y, z in bits)):
                fixed.add((v, chain))
            elif v in good and all(step(v, m) in good for m in chain):
                cells.add((v, chain))

    def faces(cell):
        v, chain = cell
        if chain:
            yield step(v, chain[0]), tuple(m ^ chain[0] for m in chain[1:])
            for q in range(len(chain)):
                yield v, chain[:q] + chain[q + 1:]

    above = {}
    for cell in cells:
        for face in faces(cell):
            if face in cells:
                above.setdefault(face, set()).add(cell)

    def remove(cell):
        cells.discard(cell)
        for face in faces(cell):
            if face in above:
                above[face].discard(cell)

    left = {}
    for dim in (3, 2, 1, 0):
        queue = deque(sorted(cells))
        while True:
            while queue:
                cell = queue.popleft()
                if cell in cells and len(above.get(cell, ())) == 1:
                    big = next(iter(above[cell]))
                    remove(big)
                    remove(cell)
                    queue.extend(faces(big))
                    queue.extend(faces(cell))
            stuck = min((c for c in cells if len(c[1]) == dim), default=None)
            if stuck is None:
                break
            left[dim] = left.get(dim, 0) + 1
            remove(stuck)
            queue = deque(faces(stuck))
    return left


def null_vector(rows, width):
    """A nonzero solution of the homogeneous equations, or None."""
    rows, pivots = [list(map(float, r)) for r in rows], []
    for col in range(width):
        r = len(pivots)
        best = max(range(r, len(rows)), key=lambda i: abs(rows[i][col]), default=None)
        if best is None or abs(rows[best][col]) < 1e-9:
            continue
        rows[r], rows[best] = rows[best], rows[r]
        rows[r] = [x / rows[r][col] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col]:
                f = rows[i][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        pivots.append(col)
    free = next((c for c in range(width) if c not in pivots), None)
    if free is None:
        return None
    vec = [0.0] * width
    vec[free] = 1.0
    for r, col in enumerate(pivots):
        vec[col] = -rows[r][free]
    return vec


def walk_to_corner(lengths, a, word):
    """Follow the proof of the component theorem. Returns the blocks left at the corner and all prices seen."""
    passes, blocks = len(word), []
    for i in range(len(lengths)):
        start = 0
        for j in range(1, passes + 1):
            if j == passes or (word[j][i] >= 0) != (word[start][i] >= 0):
                size = max(abs(word[k][i]) for k in range(start, j))
                blocks.append([i, 1 if word[start][i] >= 0 else -1, start, j, lengths[i] * (1 - cos(size))])
                start = j
    y = [blk[4] for blk in blocks]
    price = lambda y: sum(acos(max(-1.0, 1 - v / lengths[blk[0]])) for v, blk in zip(y, blocks))
    prices = [turning(word), price(y)]
    width = len(y)
    limits = [([1.0 if k == c else 0.0 for c in range(width)], 0.0) for k in range(width)]
    limits += [([1.0 if blk[2] <= j < blk[3] else 0.0 for blk in blocks], a) for j in range(passes)]
    dot = lambda r, v: sum(p * q for p, q in zip(r, v))
    for _ in range(width + 1):
        vec = null_vector([r for r, c in limits if dot(r, y) - c < 1e-9], width)
        if vec is None:
            break
        ends = []
        for sign in (1, -1):
            dirn = [sign * v for v in vec]
            far = min(((dot(r, y) - c) / -dot(r, dirn) for r, c in limits if dot(r, dirn) < -1e-9),
                      default=None)
            if far is not None:
                line = [[p + far * s / 20 * q for p, q in zip(y, dirn)] for s in range(21)]
                if all(v / lengths[blk[0]] <= 1 for v, blk in zip(line[-1], blocks)):
                    ends.append((max(map(price, line)), line))
        line = min(ends)[1]
        prices.extend(map(price, line))
        y = line[-1]
    return [(blk, v) for v, blk in zip(y, blocks) if v > 1e-7], prices
