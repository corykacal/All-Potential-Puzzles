"""Check the box that becomes any puzzle when one loose key is swapped.

The shapes are sets of unit cells. Parts slide without turning. The checker
builds the cavity, n plates, the comb and the key, then tests four things.

1. Shapes. For random dock tables it tries every whole offset of every part and
   compares the ones that fit with the short rules of the proof. It also checks
   that the box and every part are connected.
2. Puzzles. For every set of positions of one or two plates, and a sample for
   three plates, it searches all arrangements and compares solutions and
   lengths with the puzzle itself.
3. Assembly. It cuts the walls into three flat layers and takes the box apart
   by straight slides of one piece at a time. Played backwards this puts the
   box together.
4. Failure. It removes the check between comb and key and expects the
   comparison to fail.

Run: python -B lab/check_universal_box.py
"""
from __future__ import annotations

import itertools
import random
from collections import deque

STEPS = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


def box_range(xs, ys, zs):
    return itertools.product(range(xs[0], xs[1] + 1), range(ys[0], ys[1] + 1), range(zs[0], zs[1] + 1))


def cavity(n, V):
    """Empty cells of the fixed box."""
    c = set()
    for j in range(n):
        c.update(box_range((-4, 2 * V + 3 + 2 * j), (4 * j, 4 * j), (0, V + 3 + n - j)))
    for y in range(-2, 4 * n):
        if y % 4:
            c.update(box_range((0, 2 * V - 2), (y, y), (-1, 1)))
    c.update(box_range((0, 2 * V - 2), (-4, 4 * n + 4), (-1, -1)))
    c.update(box_range((0, 2 * V - 2), (4 * n + 4, 4 * n + 4), (-1, V + 2)))
    for x in range(0, 2 * V - 1, 2):
        c.update(box_range((x, x), (4 * n + 5, 4 * n + 5), (-1, V + 2)))
    for y in range(-1, 4 * n):
        if y % 4:
            c.update(box_range((-5, -2), (y, y), (3, V + 2)))
    c.update(box_range((-5, -5), (-1, 4 * n + 4), (3, V + 2)))
    c.update(box_range((-5, 2 * V - 1), (4 * n + 1, 4 * n + 4), (3, 2 * V + 2)))
    c -= {(-2, 4 * n + 1, V + 2), (-2, 4 * n + 2, V + 2)}
    return c


def plate(n, V, D, i):
    cells = set(box_range((-4, 2 * V + 2 + 2 * i), (4 * i, 4 * i), (0, V + 3 + n - i)))
    for v in range(V):
        for s in (0, 1):
            if D[v][i][s]:
                cells.discard((2 * v - s, 4 * i, 1))
                cells.discard((-2 - s, 4 * i, 3 + v))
    return cells


def comb(n, V):
    cells = set(box_range((0, 0), (-4, 4 * n + 4), (-1, -1)))
    for i in range(n):
        cells.update(box_range((0, 0), (4 * i - 2, 4 * i - 2), (-1, 1)))
        cells.add((0, 4 * i - 1, 1))
    cells.update(box_range((0, 0), (4 * n + 4, 4 * n + 4), (-1, V + 2)))
    cells.add((0, 4 * n + 3, V + 2))
    return cells


def key(n, V, good, slots=None):
    slots = good if slots is None else slots
    cells = set(box_range((-5, -5), (3, 4 * n + 4), (3, 3)))
    for i in range(n):
        cells.update(box_range((-5, -2), (4 * i + 3, 4 * i + 3), (3, 3)))
        cells.update(box_range((-2, -2), (4 * i + 1, 4 * i + 3), (3, 3)))
    cells.update(box_range((-5, 2 * V - 1), (4 * n + 3, 4 * n + 4), (3, V + 3)))
    for v in range(V):
        if good[v]:
            cells -= {(-2, 4 * n + 3, V + 2 - v), (-2, 4 * n + 4, V + 2 - v)}
        if slots[v]:
            cells -= set(box_range((2 * v, 2 * v), (4 * n + 4, 4 * n + 4), (3, V + 2)))
    return cells


def connected(cells):
    start = next(iter(cells))
    seen, todo = {start}, [start]
    while todo:
        x, y, z = todo.pop()
        for a, b, c in STEPS:
            q = (x + a, y + b, z + c)
            if q in cells and q not in seen:
                seen.add(q)
                todo.append(q)
    return len(seen) == len(cells)


def solid_box(room):
    lo = [min(c[k] for c in room) - 1 for k in range(3)]
    hi = [max(c[k] for c in room) + 1 for k in range(3)]
    return set(box_range(*zip(lo, hi))) - room


def moved(cells, o):
    return {(x + o[0], y + o[1], z + o[2]) for x, y, z in cells}


def fits(part, room):
    """Every whole offset that keeps the part in the cavity."""
    bx, by, bz = min(part)
    out = []
    for x, y, z in room:
        o = (x - bx, y - by, z - bz)
        if all((a + o[0], b + o[1], c + o[2]) in room for a, b, c in part):
            out.append(o)
    return sorted(out)


def check_shapes(n, V, D, good):
    room = cavity(n, V)
    plates = [plate(n, V, D, i) for i in range(n)]
    H, S = comb(n, V), key(n, V, good)
    assert connected(solid_box(room)) and connected(H) and connected(S)
    assert all(connected(p) for p in plates)
    for p in plates:
        assert fits(p, room) == [(0, 0, 0), (1, 0, 0)]
    hs = fits(H, room)
    assert hs == sorted((h, d, 0) for h in range(2 * V - 1) for d in (0, 1) if d == 0 or h % 2 == 0)
    ss = fits(S, room)
    assert ss == sorted((0, -d, s) for s in range(V) for d in (0, 1, 2) if d == 0 or good[s])
    at = [[moved(p, (s, 0, 0)) for s in (0, 1)] for p in plates]
    for i, j in itertools.combinations(range(n), 2):
        assert all(at[i][a].isdisjoint(at[j][b]) for a in (0, 1) for b in (0, 1))
    Hs = {o: moved(H, o) for o in hs}
    Ss = {o: moved(S, o) for o in ss}
    for (h, d, _), cells in Hs.items():
        for i in range(n):
            for s in (0, 1):
                assert cells.isdisjoint(at[i][s]) == (d == 0 or bool(D[h // 2][i][s]))
    for (_, d, v), cells in Ss.items():
        for i in range(n):
            for s in (0, 1):
                assert cells.isdisjoint(at[i][s]) == (d == 0 or bool(D[v][i][s]))
    for (h, d, _), a in Hs.items():
        for (_, e, v), b in Ss.items():
            assert a.isdisjoint(b) == (d - e >= 2 or (d - e == 1 and h % 2 == 0 and good[h // 2]))


def cube_docks(n):
    """Every position, and every pair of positions one move apart."""
    pos = list(itertools.product((0, 1), repeat=n))
    pairs = [(x, x) for x in pos]
    for x in pos:
        for i in range(n):
            if x[i] == 0:
                pairs.append((x, x[:i] + (1,) + x[i + 1:]))
    return pos, pairs


def tables(n, R):
    pos, pairs = cube_docks(n)
    D = [[[s in (x[i], y[i]) for s in (0, 1)] for i in range(n)] for x, y in pairs]
    good = [x in R and y in R for x, y in pairs]
    return pos, D, good


def machine(n, R, slots=None):
    """All legal arrangements, built from the cells themselves."""
    pos, D, good = tables(n, R)
    V = len(D)
    room = cavity(n, V)
    plates = [[moved(plate(n, V, D, i), (s, 0, 0)) for s in (0, 1)] for i in range(n)]
    H, S = comb(n, V), key(n, V, good, slots)
    Hs = {o: moved(H, o) for o in fits(H, room)}
    Ss = {o: moved(S, o) for o in fits(S, room)}
    ph = {(o, i, s): c.isdisjoint(plates[i][s]) for o, c in Hs.items() for i in range(n) for s in (0, 1)}
    ps = {(o, i, s): c.isdisjoint(plates[i][s]) for o, c in Ss.items() for i in range(n) for s in (0, 1)}
    hs = {(o, p) for o, a in Hs.items() for p, b in Ss.items() if a.isdisjoint(b)}
    legal = set()
    for x in pos:
        oh = [o for o in Hs if all(ph[o, i, x[i]] for i in range(n))]
        os = [o for o in Ss if all(ps[o, i, x[i]] for i in range(n))]
        legal.update((x, o, p) for o in oh for p in os if (o, p) in hs)
    return legal


def hidden_groups(legal):
    """Number each group of arrangements joined by moves of the comb and key."""
    group, count = {}, 0
    for start in legal:
        if start in group:
            continue
        group[start] = count
        todo = [start]
        while todo:
            x, o, p = todo.pop()
            for a, b, c in STEPS:
                for q in ((x, (o[0] + a, o[1] + b, o[2] + c), p), (x, o, (p[0] + a, p[1] + b, p[2] + c))):
                    if q in legal and q not in group:
                        group[q] = count
                        todo.append(q)
        count += 1
    return group, count


def same_puzzle(n, R, slots=None):
    """The readings are R, each reading has one hidden group, and every move of
    R is a move of one plate between its two groups."""
    legal = machine(n, R, slots)
    if {a[0] for a in legal} != set(R):
        return False
    group, count = hidden_groups(legal)
    if count != len(R):
        return False
    moves = set()
    for x, o, p in legal:
        for i in range(n):
            y = x[:i] + (1 - x[i],) + x[i + 1:]
            if (y, o, p) in legal:
                moves.add((x, y))
    want = {(x, y) for x in R for y in R if sum(a != b for a, b in zip(x, y)) == 1}
    return moves == want


def lifts_off(part, others):
    """The part can go straight up as far as we like. No other piece has a cell
    above a cell of the part."""
    low = {}
    for x, y, z in part:
        low[x, y] = min(z, low.get((x, y), z))
    return not any((x, y) in low and z >= low[x, y] for q in others for x, y, z in q)


def comes_apart(n, R, x, s):
    """Seven steps take the box apart. It starts at the position x with the comb
    in the dock that names x and with the key pulled out at height s."""
    pos, D, good = tables(n, R)
    V = len(D)
    wall = solid_box(cavity(n, V))
    base = {c for c in wall if c[2] <= -1}
    ring = {c for c in wall if 0 <= c[2] <= 2}
    lid = {c for c in wall if c[2] >= 3}
    plates = [moved(plate(n, V, D, i), (x[i], 0, 0)) for i in range(n)]
    v = pos.index(x)
    docked, free = (moved(comb(n, V), (2 * v, c, 0)) for c in (1, 0))
    k = moved(key(n, V, good), (0, 0, s))
    pieces = [base, ring, lid, docked, k] + plates
    return (all(connected(c) for c in (base, ring, lid))
            and all(a.isdisjoint(b) for a, b in itertools.combinations(pieces, 2))
            and lifts_off(lid, [base, ring, docked, k] + plates)
            and lifts_off(k, [base, ring, docked] + plates)
            and all(free.isdisjoint(q) for q in [base, ring] + plates)
            and all(lifts_off(plates[i], [base, ring, free] + plates[i + 1:]) for i in range(n))
            and lifts_off(ring, [base, docked])
            and lifts_off(docked, [base]))


def main():
    rng = random.Random(1)
    shapes = 0
    for n in (0, 1, 2, 3):
        for V in (1, 2, 3, 4):
            for _ in range(3):
                D = [[[rng.random() < .6 for _ in (0, 1)] for _ in range(n)] for _ in range(V)]
                good = [rng.random() < .5 for _ in range(V)]
                check_shapes(n, V, D, good)
                shapes += 1
    print("shapes: %d random boxes fit the short rules" % shapes)
    for n in (1, 2):
        pos = list(itertools.product((0, 1), repeat=n))
        sets = [set(c) for k in range(len(pos) + 1) for c in itertools.combinations(pos, k)]
        assert all(same_puzzle(n, R) for R in sets)
        print("puzzles: all %d sets of positions of %d plates" % (len(sets), n))
    pos = list(itertools.product((0, 1), repeat=3))
    for k in (8, 5):
        assert same_puzzle(3, set(rng.sample(pos, k)))
    print("puzzles: 2 sets of positions of 3 plates")
    boxes = 0
    for n in (0, 1, 2, 3):
        pos = list(itertools.product((0, 1), repeat=n))
        for _ in range(3):
            R = set(rng.sample(pos, rng.randint(1, len(pos))))
            V = len(tables(n, R)[1])
            for x in rng.sample(sorted(R), min(3, len(R))):
                assert comes_apart(n, R, x, rng.randrange(V))
                boxes += 1
    print("assembly: %d boxes come apart into single pieces" % boxes)
    R = {(0, 0), (1, 1)}
    _, D, good = tables(2, R)
    assert not same_puzzle(2, R, [True] * len(D))
    print("failure: without the check between comb and key the puzzle changes")


if __name__ == "__main__":
    main()
