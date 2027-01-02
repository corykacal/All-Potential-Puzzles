# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""Parts that may turn: where the box of plates and rods fails, and a box of straight bars that does not.

Part 1 puts one leaning rod into the box of proofs/PlatesOnRods.lean. All parts are trimmed by the same
small amount and the walls are exact. The rod leans from one corner of its windows to another, so that
two pieces of a rule can be wrong at the same time. Every position on the way is checked with exact
fractions.

Part 2 is the box of proofs/LevelRods.lean. All parts are straight bars with small bumps. They lie in
two crossing layers of flat channels and slide along their own length only. Lengths are in units, and
a step is 20 units. Parts are trimmed by one unit. Here we check the rule gadget, the contacts at whole
places, and how far a rigid bar can turn in its channel.

Run `python -B lab/level_rods.py` for a short report.
"""
from fractions import Fraction as Q
from itertools import product
import random

# ---------------------------------------------------------------- 1. a leaning rod in the old box


def turned(box, turn, shift):
    """Corners of a rectangle after a turn with (cosine, sine) and a shift. A positive sine leans to +x."""
    (c, s), (a, b), (x0, x1, y0, y1) = turn, shift, box
    return [(x * c + y * s + a, -x * s + y * c + b) for x, y in ((x0, y0), (x1, y0), (x1, y1), (x0, y1))]


def gap(corners, box, turn):
    """The best distance between a turned rectangle and a fixed one along their side directions."""
    c, s = turn
    x0, x1, y0, y1 = box
    fixed = [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
    best = None
    for d in ((1, 0), (0, 1), (c, -s), (s, c)):
        a = [d[0] * x + d[1] * y for x, y in corners]
        b = [d[0] * x + d[1] * y for x, y in fixed]
        here = max(min(a) - max(b), min(b) - max(a))
        best = here if best is None else max(best, here)
    return best


def old_box(plates, t):
    """The layer z = 0 of the box for the rule "first piece or last piece": rod, walls, and the plates."""
    top, far = 3 * plates, 40
    rod = [(2 + t, 3 - t, -1 + t, top + 2 - t), (2 + t, 5 - t, -1 + t, -t),
           (2 + t, 5 - t, top + 1 + t, top + 2 - t)]
    rod += [(t, 5 - t, 3 * i + 1 + t, 3 * i + 2 - t) for i in (0, plates - 1)]
    walls = [(-far, far, -far, -1), (-far, far, top + 2, top + far)]
    for y in range(0, top + 1, 3):
        walls += [(-far, 2, y, y + 1), (4, far, y, y + 1)]
    for y in (-1, top + 1):
        walls += [(-far, 2, y, y + 1), (6, far, y, y + 1)]

    def plate(i, s):
        """Plate i at the place s. The last plate has stop 0 and the first has stop 1."""
        y0, y1 = 3 * i + 1 + s + t, 3 * i + 2 + s - t
        if i in (0, plates - 1):
            stop = (5 + t, 6 - t, y0, y1) if i == 0 else (t, 1 - t, y0, y1)
            return [(-far, -t, y0, y1), (6 + t, far, y0, y1), stop]
        return [(-far, 2 - t, y0, y1), (4 + t, far, y0, y1)]
    return rod, walls, plate


def lean(plates, t):
    """The tangent of the half angle and the shift that leave the most room, found with floating numbers."""
    rod, _, _ = old_box(plates, float(t))
    top, best = 3 * plates, None
    for k in range(1, 400):
        u = k / (320 * (top + 3))
        pts = [turned(r, ((1 - u * u) / (1 + u * u), 2 * u / (1 + u * u)), (0, 0)) for r in rod]
        x = [[p[0] for p in q] for q in pts]
        y = [[p[1] for p in q] for q in pts]
        low = max(2 - min(x[0]), 1 - float(t) - min(x[4]))       # right of the windows' left side and of one stop
        high = min(4 - max(x[0]), 5 + float(t) - max(x[3]))      # left of their right side and of the other stop
        down = max(-1 - min(y[1]), 1 - min(y[3]), top - 2 - min(y[4]), top + 1 - min(y[2]))
        up = min(top + 2 - max(y[2]), -max(y[1]), 3 - max(y[3]), top - max(y[4]))
        room = min(high - low, up - down) / 2
        if best is None or room > best[0]:
            best = (room, k, (high + low) / 2, (up + down) / 2)
    room, k, a, b = best
    return room, Q(k, 320 * (top + 3)), Q(round(a * 10 ** 4), 10 ** 4), Q(round(b * 10 ** 4), 10 ** 4)


def nearest(rod, turn, shift, fixed):
    """The least distance from the turned rod to the fixed boxes, found along their side directions."""
    least = None
    for r in rod:
        pts = turned(r, turn, shift)
        y0, y1 = min(p[1] for p in pts), max(p[1] for p in pts)
        for f in fixed:
            far = max(f[2] - y1, y0 - f[3])
            if least is None or far < least:
                here = gap(pts, f, turn)
                least = here if least is None else min(least, here)
    return least


def leaning_rod(plates, t, samples=100):
    """Lean the rod, then move the last plate to its wrong place while the first plate is wrong too.

    Returns the least exact distance at the sampled positions minus the largest movement between two
    neighboring samples. A positive number means that every position on the way is legal. Returns None
    if no lean was found.
    """
    room, u, a, b = lean(plates, t)
    if room <= 0:
        return None
    rod, walls, plate = old_box(plates, t)
    top = 3 * plates
    others = [q for i in range(1, plates - 1) for q in plate(i, 0)]
    fixed = walls + others + plate(0, 0) + plate(plates - 1, 1)
    least = None
    for k in range(samples + 1):
        v = u * Q(k, samples)
        here = nearest(rod, ((1 - v * v) / (1 + v * v), 2 * v / (1 + v * v)),
                       (a * Q(k, samples), b * Q(k, samples)), fixed)
        least = here if least is None else min(least, here)
    move = (2 * u * (top + 8) + abs(a) + abs(b)) / samples   # no point of the rod is farther than top + 8
    # The last plate now slides down by one cell. Its stop sweeps a column next to the arm.
    y0 = top - 2
    swept = [(x0, x1, y0 + t, y0 + 2 - t) for x0, x1 in ((-40, -t), (6 + t, 40), (t, 1 - t))]
    slide = nearest(rod, ((1 - u * u) / (1 + u * u), 2 * u / (1 + u * u)), (a, b), swept)
    return min(least - move, slide)


def first_failure(t, samples=100, most=40):
    """The least number of plates for which the leaning rod tried here breaks the rule."""
    for plates in range(2, most):
        if lean(plates, t)[0] > 0:
            got = leaning_rod(plates, t, samples)
            if got is not None and got > 0:
                return plates, got
    return None


# ---------------------------------------------------------------- 2a. the rule gadget

STEP = 20
ROW, EDGE, SLOT, WIDE = 200, 60, 60, 180


def literals(rule):
    """Three literals or None. Short rules repeat theirs. A rule with a piece and its opposite is dropped."""
    if any((i, not s) in rule for i, s in rule):
        return "free"
    return [(rule * 3)[k] if rule else None for k in range(3)]


def bans(pieces, rules):
    """Forbidden pairs (horizontal bar, upright bar, place, place).

    Horizontal bars are the pieces, with two places, and one bar v for each rule. Upright bars are u and w
    for each rule. Hidden bars have three places.
    """
    out = set()
    for r, rule in enumerate(rules):
        got = literals(rule)
        if got == "free":
            continue
        v, u, w = ("v", r), ("u", r), ("w", r)
        out.add((v, u, 1, 1))
        out |= {(v, w, 2, 0), (v, w, 2, 1), (v, w, 0, 1), (v, w, 0, 2)}
        for bar, place, lit in ((u, 2, got[0]), (w, 2, got[1]), (u, 0, got[2]), (w, 0, got[2])):
            if lit is None:
                out |= {(v, bar, p, place) for p in range(3)}
            else:
                piece, sign = lit
                out.add((("piece", piece), bar, 0 if sign else 1, place))
    return out


def machine(pieces, rules):
    rows = [("piece", i) for i in range(pieces)] + [("v", r) for r in range(len(rules))]
    cols = [(c, r) for r in range(len(rules)) for c in "uw"]
    top = {b: 1 if b[0] == "piece" else 2 for b in rows + cols}
    return rows, cols, top, bans(pieces, rules)


def whole_classes(rows, cols, top, ban):
    """Connected classes of the legal whole arrangements. A step moves one bar by one place."""
    bars = rows + cols
    at = {b: j for j, b in enumerate(bars)}
    pairs = [(at[h], at[w], a, b) for h, w, a, b in ban]
    near = {j: [q for q in pairs if max(q[0], q[1]) == j] for j in range(len(bars))}
    legal = [()]
    for j, b in enumerate(bars):
        legal = [s + (n,) for s in legal for n in range(top[b] + 1)
                 if not any((s + (n,))[h] == a and (s + (n,))[w] == c for h, w, a, c in near[j])]
    legal = set(legal)
    name, count = {}, 0
    for first in sorted(legal):
        if first in name:
            continue
        name[first], todo = count, [first]
        while todo:
            s = todo.pop()
            for j in range(len(bars)):
                for d in (-1, 1):
                    q = s[:j] + (s[j] + d,) + s[j + 1:]
                    if q in legal and q not in name:
                        name[q] = count
                        todo.append(q)
        count += 1
    return name


def puzzle_classes(pieces, rules):
    good = {s for s in product((False, True), repeat=pieces)
            if all(any(s[i] == v for i, v in rule) for rule in rules)}
    name, count = {}, 0
    for first in sorted(good):
        if first in name:
            continue
        name[first], todo = count, [first]
        while todo:
            s = todo.pop()
            for i in range(pieces):
                q = s[:i] + (not s[i],) + s[i + 1:]
                if q in good and q not in name:
                    name[q] = count
                    todo.append(q)
        count += 1
    return name


def same_puzzle(pieces, rules):
    """Do the classes of the machine match the classes of the puzzle, for all hidden places?"""
    whole = whole_classes(*machine(pieces, rules))
    puzzle = puzzle_classes(pieces, rules)
    pair = {}
    for s, c in whole.items():
        shown = tuple(n == 1 for n in s[:pieces])
        if shown not in puzzle or pair.setdefault(c, puzzle[shown]) != puzzle[shown]:
            return False
    return len(set(pair.values())) == len(pair) and set(pair.values()) == set(puzzle.values())


# ---------------------------------------------------------------- 2b. the solids


def turn_over(box):
    """The frame of an upright bar: x and y change places and z is counted from the top."""
    x0, x1, y0, y1, z0, z1 = box
    return (y0, y1, x0, x1, 60 - z1, 60 - z0)


def solids(rows, cols, top, ban, place, trim=0):
    """The boxes of every bar at whole or broken places, each box smaller by `trim` on every side."""
    out = {}
    for lie, (mine, other) in enumerate(((rows, cols), (cols, rows))):
        for i, b in enumerate(mine):
            s, y = place[b] * STEP, ROW * i + EDGE
            long = ROW * len(other) + 160 - STEP * top[b]
            boxes = [(s, long + s, y, y + WIDE, 0, 20)]
            for h, w, p, q in ban:
                me, you, a, c = (h, w, p, q) if lie == 0 else (w, h, q, p)
                if me == b:
                    x0 = ROW * other.index(you) + EDGE + 60 * a + s
                    y0 = y + 80 * c
                    boxes.append((x0, x0 + 20, y0, y0 + 20, 0, 40))
            boxes = [(x0 + trim, x1 - trim, y0 + trim, y1 - trim, z0 + trim, z1 - trim)
                     for x0, x1, y0, y1, z0, z1 in boxes]
            out[b] = boxes if lie == 0 else [turn_over(q) for q in boxes]
    return out


def overlap(a, b):
    return all(max(a[2 * k], b[2 * k]) < min(a[2 * k + 1], b[2 * k + 1]) for k in range(3))


def in_hollow(box, m, n):
    """Is the box inside the hollow for m rows and n columns? It is enough to look at each z layer."""
    x0, x1, y0, y1, z0, z1 = box
    def lane(lo, hi, count):
        return any(ROW * i + EDGE <= lo and hi <= ROW * i + EDGE + WIDE for i in range(count))
    fine = 0 <= z0 and z1 <= 60
    if z0 < 20:
        fine = fine and 0 <= x0 and x1 <= ROW * n + 160 and lane(y0, y1, m)
    if z1 > 20 and z0 < 40:
        fine = fine and lane(x0, x1, n) and lane(y0, y1, m)
    if z1 > 40:
        fine = fine and 0 <= y0 and y1 <= ROW * m + 160 and lane(x0, x1, n)
    return fine


def solids_match(rows, cols, top, ban):
    """At all pairs of whole places, two bars overlap exactly when the pair is forbidden."""
    zero = {b: 0 for b in rows + cols}
    for h in rows:
        for w in cols:
            for a in range(top[h] + 1):
                for b in range(top[w] + 1):
                    s = solids(rows, cols, top, ban, {**zero, h: a, w: b})
                    if not all(in_hollow(q, len(rows), len(cols)) for q in s[h] + s[w]):
                        return False
                    if any(overlap(p, q) for p in s[h] for q in s[w]) != ((h, w, a, b) in ban):
                        return False
    for mine in (rows, cols):
        for x in range(len(mine)):
            for y in range(x):
                s = solids(rows, cols, top, ban, zero)
                if any(overlap(p, q) for p in s[mine[x]] for q in s[mine[y]]):
                    return False
    return True


# ---------------------------------------------------------------- 2c. how far a bar can turn


def rotation(v):
    """An exact rotation about the axis v. Its half angle has the tangent |v|."""
    a, b, c = v
    n = 1 + a * a + b * b + c * c
    return [[1 - 2 * (b * b + c * c) / n, 2 * (a * b - c) / n, 2 * (a * c + b) / n],
            [2 * (a * b + c) / n, 1 - 2 * (a * a + c * c) / n, 2 * (b * c - a) / n],
            [2 * (a * c - b) / n, 2 * (b * c + a) / n, 1 - 2 * (a * a + b * b) / n]]


def put(r, d, p):
    return [sum(r[i][j] * p[j] for j in range(3)) + d[i] for i in range(3)]


def back(r, d, p):
    return [sum(r[j][i] * (p[j] - d[j]) for j in range(3)) for i in range(3)]


def random_pose(rng, long, stroke, near=None):
    """A random rigid placement whose trimmed plank fits in the channel, often pressed against its walls.

    With `near`, the travel stays within 10.5 units of that value.
    """
    corners = list(product((1, long - 1), (1, WIDE - 1), (1, 19)))
    room = (long + stroke, WIDE, 20)
    v = [Q(rng.randint(-1000, 1000), 1000 * k) for k in (WIDE, long, long)]
    lo, hi = Q(0), Q(40)
    for _ in range(12):
        mid = (lo + hi) / 2
        r = rotation([mid * c for c in v])
        size = [max(put(r, (0, 0, 0), c)[i] for c in corners) - min(put(r, (0, 0, 0), c)[i] for c in corners)
                for i in range(3)]
        lo, hi = (mid, hi) if all(s <= q for s, q in zip(size, room)) else (lo, mid)
    r = rotation([lo * rng.choice((1, 1, Q(1, 2))) * c for c in v])
    d = []
    for i in range(3):
        x = [put(r, (0, 0, 0), c)[i] for c in corners]
        slack = room[i] - (max(x) - min(x))
        d.append(-min(x) + slack * rng.choice((0, 1, Q(rng.randint(0, 100), 100))))
        if i == 0 and near is not None:
            want = near + Q(rng.choice((-105, 105, rng.randint(-105, 105))), 10) - put(r, d + [0, 0], (1, 1, 1))[0] + 1
            d[0] = min(max(d[0] + want, -min(x)), -min(x) + slack)
    return r, d


def worst_errors(rng, trials=300):
    """Largest distances seen between the true material point and the one of the copy that only slides."""
    worst = [Q(0)] * 3
    for _ in range(trials):
        n = rng.choice((1, 1, 2, 5))
        long, stroke = ROW * n + 120, 40
        r, d = random_pose(rng, long, stroke)
        s = put(r, d, (1, 1, 1))[0] - 1
        for k in range(n):
            for x, y in product((0, WIDE), (0, WIDE)):
                p = (ROW * k + EDGE + x, y, 30)
                a = back(r, d, p)
                e = (abs(a[0] - (p[0] - s)), abs(a[1] - p[1]), abs(a[2] - p[2]))
                worst = [max(u, w) for u, w in zip(worst, e)]
    return worst


def bumps_meet(rng, trials=200):
    """Two turned bars near a forbidden pair of places always share a point of their trimmed bumps.

    The point lies on the middle level. Along each direction it is 3/8 of the way from the middle of the
    bump of the other bar to the middle of the bump of this bar.
    """
    for _ in range(trials):
        a, b = rng.randint(0, 2), rng.randint(0, 2)
        poses = [random_pose(rng, ROW + 120, 40, 20 * n) for n in (a, b)]
        s = [put(r, d, (1, 1, 1))[0] - 1 for r, d in poses]
        if max(abs(s[0] - 20 * a), abs(s[1] - 20 * b)) > Q(21, 2):
            return False
        x = EDGE + 80 * a + 10 + 3 * (s[0] - 20 * a) / 8
        y = EDGE + 80 * b + 10 + 3 * (s[1] - 20 * b) / 8
        one = back(*poses[0], (x, y - EDGE, 30))
        two = back(*poses[1], (y, x - EDGE, 30))
        for got, mine, yours in ((one, a, b), (two, b, a)):
            if not (EDGE + 60 * mine + 1 <= got[0] <= EDGE + 60 * mine + 19 and
                    80 * yours + 1 <= got[1] <= 80 * yours + 19 and 1 <= got[2] <= 39):
                return False
    return True


def random_rules(rng, pieces, count):
    return [[(rng.randrange(pieces), rng.random() < 0.5) for _ in range(rng.choice((1, 2, 3, 3, 3)))]
            for _ in range(count)]


def report():
    for t, n in ((Q(1, 10), 6), (Q(1, 20), 14)):
        print(f"old box, trim {t}, {n} plates: a leaning rod breaks the rule,"
              f" exact margin {float(leaning_rod(n, t)):.4f}", flush=True)
    rng = random.Random(7)
    lists = [(3, random_rules(rng, 3, k)) for k in (1, 1, 2, 2) for _ in range(6)]
    print("rule lists that match:", sum(same_puzzle(n, f) for n, f in lists), "of", len(lists))
    print("solids that match:", sum(solids_match(*machine(n, f)) for n, f in lists[:12]), "of 12")
    print("largest errors of a turned bar in units:", [round(float(x), 3) for x in worst_errors(rng)])
    print("bumps near a forbidden pair always meet:", bumps_meet(rng))


if __name__ == "__main__":
    report()
