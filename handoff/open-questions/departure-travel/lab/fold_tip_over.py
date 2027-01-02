"""Finite models for research/travel/fold_tip_over.md: an arm under a low bridge when links pass horizontal."""
from itertools import combinations, product
from math import acos, asin, cos, pi, sqrt


def drop(lengths, pose):
    return sum(l * (1 - cos(t)) for l, t in zip(lengths, pose))


def centre(lengths, b):
    """Pose of least lowering with total bend b < pi, every link bent, and the common value of l sin u."""
    k = min(range(len(lengths)), key=lengths.__getitem__)
    short = lengths[k]
    past = b > sum(asin(short / l) for l in lengths)

    def pose(h):
        u = [asin(min(1.0, h / l)) for l in lengths]
        if past:
            u[k] = pi - u[k]
        return u

    lo, hi = 0.0, short
    for _ in range(100):
        h = (lo + hi) / 2
        if (sum(pose(h)) > b) == past:
            lo = h
        else:
            hi = h
    return pose((lo + hi) / 2), (lo + hi) / 2


def least_drop(lengths, b):
    return drop(lengths, centre(lengths, b)[0])


def drop_at_half_turn(lengths):
    """Limit of least_drop at total bend pi."""
    short = min(lengths)
    others = sum(1 / l for l in lengths) - 1 / short
    if others <= 1 / short:
        return 2 * short
    return least_drop(lengths, pi - 1e-9)


def activation(lengths, a):
    """Least b < pi at which the whole face is clear, or None."""
    if drop_at_half_turn(lengths) <= a:
        return None
    lo, hi = 0.0, pi - 1e-9
    for _ in range(60):
        b = (lo + hi) / 2
        if least_drop(lengths, b) < a:
            lo = b
        else:
            hi = b
    return hi


def supports(n):
    return [s for k in range(1, n + 1) for s in combinations(range(n), k)]


def tip_times(lengths, a):
    """Activation of every support when only the tip meets the bridge."""
    return {s: activation([lengths[i] for i in s], a) for s in supports(len(lengths))}


def whole_times(lengths, a):
    """Activations (body, flat, filled) for the whole-arm rule with a last link shorter than a."""
    *body, last = lengths
    assert last < a <= last + body[-1]
    plain = tip_times(body, a)
    flat, filled = {}, {}
    for s in supports(len(body)):
        part = [body[i] for i in s]
        t = activation(part, a - last)
        t = None if t is None or t >= pi / 2 else t
        flat[s] = None if t is None else pi / 2 + t
        if t is None or centre(part, t)[1] >= last:
            filled[s] = flat[s]
        else:
            filled[s] = activation(part + [last], a)
    return plain, flat, filled


def first_extra(lengths, a):
    """First additional change below pi for the whole-arm rule, or None."""
    _, flat, filled = whole_times(lengths, a)
    return min((flat[s] for s in flat if flat[s] is not None and flat[s] != filled[s]), default=None)


def signed(times, b, layer=0):
    return [tuple((i, e, layer) for i, e in zip(s, signs)) for s, t in times.items()
            if t is not None and t <= b for signs in product((1, -1), repeat=len(s))]


def whole_model(times, b):
    """Body complex with two copies of the flat complex glued along cylinders on the filled complex."""
    plain, flat, filled = times
    cells = set(signed(plain, b))
    for side in (1, -1):
        cells.update(signed(flat, b, side))
        for low in signed(filled, b):
            top = [(i, e, side) for i, e, _ in low]
            for q in range(len(low)):
                prism = list(low[:q + 1]) + top[q:]
                for k in range(1, len(prism) + 1):
                    cells.update(combinations(prism, k))
    return cells


def rank(columns):
    pivots = {}
    for col in columns:
        while col:
            top = col.bit_length()
            if top not in pivots:
                pivots[top] = col
                break
            col ^= pivots[top]
    return len(pivots)


def betti(cells):
    """Betti numbers over the field with two elements. A cell is a tuple of vertices in a fixed order."""
    levels = {}
    for c in cells:
        levels.setdefault(len(c), []).append(c)
    top = max(levels, default=0)
    ranks = {1: 0, top + 1: 0}
    for k in range(2, top + 1):
        rows = {c: i for i, c in enumerate(levels[k - 1])}
        ranks[k] = rank(sum(1 << rows[c[:q] + c[q + 1:]] for q in range(k)) for c in levels[k])
    return tuple(len(levels[k]) - ranks[k] - ranks[k + 1] for k in range(1, top + 1))


def tip_clear(lengths, a):
    return lambda pose: drop(lengths, pose) >= a


def whole_clear(lengths, a):
    """Every joint after the base stays under the ceiling."""
    tails = [sum(lengths[j:]) for j in range(1, len(lengths) + 1)]
    return lambda pose: all(drop(lengths[:j], pose[:j]) + tail >= a for j, tail in enumerate(tails, 1))


def direction_betti(n, clear, b, size):
    """Betti numbers of the clear directions of two or three links, on a triangulated sphere of directions."""
    grid = [p for p in product(range(-size, size + 1), repeat=n) if sum(map(abs, p)) == size]
    good = {p for p in grid if clear([b * c / size for c in p])}
    steps = [s for s in product((-1, 0, 1), repeat=n) if sum(map(abs, s)) == 2]
    step = lambda p, s: tuple(x + y for x, y in zip(p, s))
    near = {p: {q for s in steps for q in [step(p, s)] if sum(map(abs, q)) == size} for p in grid}
    parent = {p: p for p in good}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    edges = triangles = 0
    for p in good:
        for q in near[p] & good:
            if p < q:
                edges += 1
                parent[find(p)] = find(q)
                triangles += sum(r > q for r in near[p] & near[q] & good) if n == 3 else 0
    parts = sum(find(p) == p for p in good)
    full = len(good) == len(grid)
    if n == 2:
        return parts, edges - len(good) + parts
    return parts, parts + full - (len(good) - edges + triangles), int(full)


def trim(numbers, size):
    numbers = tuple(numbers) + (0,) * size
    assert not any(numbers[size:])
    return numbers[:size]


def lattice_plays(clear, half, steps, price, bend):
    """Components of all timed lattice plays of a two-link arm, reversals included.

    Angles are integers and a half turn is `half`. The carriage has places 0 to `steps`, and the bridge
    covers all places but the two ends. A carriage step costs `price`. Excess half budget is `bend`.
    Each homotopy swaps neighboring steps across a clear square, cancels a step with its reverse, or moves
    a step and a later return step from one link to the other through clear poses. All three are homotopies
    of real plays at the same budget, because lowering is monotone in each angle between two lattice values.
    Returns the number of components by final angles and the number of plays."""
    axes = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    budget = steps * price + 2 * bend
    ends = [(0, 0), (2 * half, 0), (-2 * half, 0), (0, 2 * half), (0, -2 * half)]
    safe = {}

    def legal(x, u, v):
        if not 0 < x < steps:
            return 0 <= x <= steps
        if (u, v) not in safe:
            safe[u, v] = clear((u * pi / half, v * pi / half))
        return safe[u, v]

    def slide(u, v, s, t):
        """The pose moves straight from (u, v) by minus one step s and plus one step t."""
        key = u, v, s, t
        if key not in safe:
            du, dv = axes[t][1] - axes[s][1], axes[t][2] - axes[s][2]
            safe[key] = all(clear(((u + du * r / 16) * pi / half, (v + dv * r / 16) * pi / half))
                            for r in range(17))
        return safe[key]

    plays = {}
    stack = [("", 0, 0, 0, budget)]
    while stack:
        word, x, u, v, left = stack.pop()
        if x == steps and (u, v) in ends:
            plays[word] = (u, v)
        for k, (dx, du, dv) in enumerate(axes):
            y, p, q = x + dx, u + du, v + dv
            rest = left - (price if dx else 1)
            if legal(y, p, q) and min(abs(p - e) + abs(q - f) for e, f in ends) + price * (steps - y) <= rest:
                stack.append((word + str(k), y, p, q, rest))
    parent = {w: w for w in plays}

    def find(w):
        while parent[w] != w:
            parent[w] = parent[parent[w]]
            w = parent[w]
        return w

    for w in plays:
        for i in range(len(w) - 1):
            s, t = w[i], w[i + 1]
            if s == t:
                continue
            other = w[:i] + w[i + 2:] if int(s) ^ 1 == int(t) else w[:i] + t + s + w[i + 2:]
            if other in parent:
                parent[find(w)] = find(other)
        places = [(0, 0, 0)]
        for k in map(int, w):
            places.append(tuple(p + q for p, q in zip(places[-1], axes[k])))
        for i, s in enumerate(map(int, w)):
            for t in ((4, 5) if s in (2, 3) else (2, 3) if s > 3 else ()):
                for j in range(i + 1, len(w)):
                    x, u, v = places[j]
                    if 0 < x < steps and not slide(u, v, s, t):
                        break
                    if int(w[j]) == s ^ 1:
                        other = w[:i] + str(t) + w[i + 1:j] + str(t ^ 1) + w[j + 1:]
                        parent[find(w)] = find(other)
    count = {}
    for w in plays:
        if find(w) == w:
            count[plays[w]] = count.get(plays[w], 0) + 1
    return count, len(plays)


def two_link_edge(first, second, a):
    """Closed form for the activation of both links of a two-link arm."""
    r = first + second - a
    return acos((r * r - first * first - second * second) / (2 * first * second))


def flat_first(body, last, a):
    """Two links, whole-arm rule: budget for a lean of the body with the last link laid flat, and its force test."""
    c = a - last
    return pi / 2 + acos(1 - c / body), last > sqrt(2 * body * c - c * c)
