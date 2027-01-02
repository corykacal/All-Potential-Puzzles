"""Checks for one_shaft.py. Run: python -B lab/test_one_shaft.py"""
import random
from fractions import Fraction as F

from one_shaft import (FIVE, NUT, arrangements, box, finer, free, half_stop_is_simple, half_stops, home,
                       move_kinds, search, stop_sizes)


def random_parts(rng, N, layers, rings, count, arcs=False):
    parts, used = [], set()
    for _ in range(count):
        if arcs:
            r, i, j, w = rng.randrange(rings), rng.randrange(N), rng.randrange(layers), rng.randint(1, N)
            part = {(r, (i + a) % N, j) for a in range(w)}
        else:
            part = {(rng.randrange(rings), rng.randrange(N), rng.randrange(layers))
                    for _ in range(rng.randint(1, 4))}
        if part & used:
            continue
        used |= part
        parts.append(part)
    return parts


def test_finer_steps_add_nothing():
    """Steps of half a click and half a layer reach the same whole arrangements as whole steps."""
    rng, moved = random.Random(1), 0
    for trial in range(150):
        N, L = rng.randint(2, 4), rng.choice((0, 0, 1, -1, 2))
        parts = random_parts(rng, N, 2, 2, 3)
        if L == 0:
            parts.append(box(N, 2, 2))
            fixed = 1
        else:                       # a block in the thread stops the others
            fixed = 1
            block = {(r, rng.randrange(N), j) for r in range(2) for j in (-1, 2)}
            parts.append(block)
        movers = list(range(len(parts) - fixed))
        start = [(0, 0)] * len(parts)
        if not free(N, L, parts, start):
            continue
        try:
            whole = search(N, L, parts, movers, start, limit=3000)
            half = search(2 * N, 2 * L, finer(2, parts), movers, start, limit=60000)
        except OverflowError:
            continue
        rounded = {tuple((i // 2, j // 2) for i, j in a) for a in half if all(i % 2 == j % 2 == 0 for i, j in a)}
        assert rounded == whole
        # every half arrangement rounds down to one that whole steps reach
        assert all(tuple(home(N, L, (i // 2, j // 2)) for i, j in a) in whole for a in half)
        moved += len(whole) > 1
    assert moved > 20, moved
    return moved


def test_single_parts():
    """Arcs shorter than a full turn together need no groups. A full track needs them."""
    rng, short, needed = random.Random(2), 0, 0
    for trial in range(400):
        N = rng.randint(2, 5)
        arcs = random_parts(rng, N, 2, 2, rng.randint(1, 3), arcs=True)
        parts = arcs + [box(N, 2, 2)]
        movers, start = list(range(len(arcs))), [(0, 0)] * len(parts)
        try:
            group = search(N, 0, parts, movers, start, limit=20000)
        except OverflowError:
            continue
        one = search(N, 0, parts, movers, start, single=True)
        if sum(len(a) for a in arcs if len(a) < N) < N:
            short += 1
            assert one == group
        else:
            needed += one != group
    assert short > 50 and needed > 0
    for N in range(2, 7):           # the smallest example, a tab and a slot that fill one track
        parts = [{(0, 0, 0)}, {(0, i, 0) for i in range(1, N)}, box(N, 1, 1)]
        start = [(0, 0)] * 3
        assert len(search(N, 0, parts, [0, 1], start, single=True)) == 1
        assert len(search(N, 0, parts, [0, 1], start)) == N
    return short, needed


def test_single_blocks():
    """The same for bent blocks that fill several rings and layers, among full rings and loose walls."""
    rng, short, tight, needed = random.Random(3), 0, 0, 0
    for trial in range(4000):
        N, parts, used = rng.randint(2, 5), [], set()
        for _ in range(rng.randint(2, 3)):
            rings, w, j = rng.choice(((0,), (1,), (0, 1))), min(N, rng.choice((1, 2, 3, N))), rng.randrange(2)
            i, h = rng.randrange(N), rng.randint(1, 2 - j)
            parts.append({(r, (i + a) % N, j + b) for r in rings for a in range(w) for b in range(h)})
        total = sum(w for w in (len({i for _, i, _ in p}) for p in parts) if w < N)
        if sum(map(len, parts)) > len(set().union(*parts)) or total > N:
            continue
        used = set().union(*parts)
        walls = {(r, i, j) for r in range(2) for i in range(N) for j in range(2) if rng.random() < .2} - used
        parts.append(box(N, 2, 2) | walls)
        movers, start = list(range(len(parts) - 1)), [(0, 0)] * len(parts)
        same = search(N, 0, parts, movers, start) == search(N, 0, parts, movers, start, single=True)
        if total < N:
            short += 1
            assert same
        else:
            tight += 1
            needed += not same
    assert short > 500 and needed > 20
    return short, tight, needed


def test_threads():
    assert set(stop_sizes(3, (0, 1))) == {0, 1}
    assert max(stop_sizes(4, (0, 1))) == 2
    assert max(stop_sizes(2, (1, 4))) == 3
    assert [len(move_kinds(n)) for n in (2, 3)] == [3, 15]
    assert all(abs(x) <= 1 for v in move_kinds(3) for x in v)
    stops = half_stops()
    assert len(stops) == 192 and all(map(half_stop_is_simple, stops))
    # nut and bolt move only together, one turning and the other sliding
    assert arrangements(*NUT) == {((0, 0, 0, 0), (1, 0, 0, -1))}
    # five parts have one way, and it has a corner at a half stop
    h = F(1, 2)
    corner = (h, h, -h, 0, 0, h, -h, h)
    assert arrangements(*FIVE) == {((0,) * 8, corner), (corner, (1, 1, 0, 0, 0, 0, 0, 0))}

# A second check of the examples with threads. It uses nothing from one_shaft.py. Pins are polygons, a slot is
# the pin swept along a path, and a pin is in its slot when the slot covers its whole area.

SQUARE = [(0, 0), (1, 0), (1, 1), (0, 1)]


def area(p):
    return sum(a[0] * b[1] - b[0] * a[1] for a, b in zip(p, p[1:] + p[:1])) / F(2)


def clip(p, q):
    """The part of the convex polygon p inside the convex polygon q. Corners run counterclockwise."""
    for a, b in zip(q, q[1:] + q[:1]):
        side = [(b[0] - a[0]) * (z[1] - a[1]) - (b[1] - a[1]) * (z[0] - a[0]) for z in p]
        out = []
        for u, v, s, t in zip(p, p[1:] + p[:1], side, side[1:] + side[:1]):
            if s >= 0:
                out.append(u)
            if s * t < 0:
                k = F(s) / (s - t)
                out.append((u[0] + k * (v[0] - u[0]), u[1] + k * (v[1] - u[1])))
        p = out
    return p


def sweep(pin, a, b):
    """The hull of a pin at the place a and at the place b."""
    pts = sorted({(x + c[0], y + c[1]) for x, y in pin for c in (a, b)})

    def chain(ps):
        h = []
        for p in ps:
            while len(h) > 1 and (h[-1][0] - h[-2][0]) * (p[1] - h[-2][1]) <= (h[-1][1] - h[-2][1]) * (p[0] - h[-2][0]):
                h.pop()
            h.append(p)
        return h[:-1]
    return chain(pts) + chain(pts[::-1])


def in_slot(pin, path, x):
    here = [(a + x[0], b + x[1]) for a, b in pin]
    bits = [clip(here, sweep(pin, a, b)) for a, b in zip(path, path[1:])]
    twice = area(clip(bits[0], sweep(pin, *path[1:]))) if len(bits) == 2 and bits[0] else 0
    return sum(area(b) for b in bits if b) - twice == area(here)


def test_pins_as_polygons(step=4):
    minus = lambda p, q: (p[0] - q[0], p[1] - q[1])
    grid = [(F(i, step), F(j, step)) for i in range(-2 * step, 2 * step + 1) for j in range(-2 * step, 2 * step + 1)]
    path = {"AD": [(0, 0), (1, 1)], "BD": [(0, 0), (-1, 0)], "CD": [(0, 0), (0, 1)], "BC": [(-1, -1), (0, 0)],
            "EB": [(0, 0), (0, 1)], "EC": [(0, 0), (-1, 0)], "EA": [(0, 0), (-1, 0), (-1, -1)]}
    fit = {k: {x for x in grid if in_slot(SQUARE, p, x)} for k, p in path.items()}
    free = {(a, b, c, e) for a in fit["AD"] for b in fit["BD"] for c in fit["CD"] if minus(b, c) in fit["BC"]
            for e in grid if minus(e, b) in fit["EB"] and minus(e, c) in fit["EC"] and minus(e, a) in fit["EA"]}
    way = [(F(i, step), F(min(i, step - i), step)) for i in range(step + 1)]
    assert free == {((a, a), (-b, 0), (0, b), (-b, b)) for a, b in way}
    # no two parts ever shift against each other by more than one click or one layer
    assert all(abs(x) <= 1 for s in free for p in s for q in s + ((0, 0),) for x in minus(p, q))
    # two leads that differ by k layers a click: a pin with slanted ends has to go 1/k of a click aside,
    # and a pin that is a plain square slips straight down
    for k in 2, 3:
        slot = [(0, 1), (F(-1, k), 0), (0, 0)]
        slanted = [(0, 0), (1, 0), (1 + F(1, k), 1), (F(1, k), 1)]
        down = [(0, F(i, 12)) for i in range(13)]
        assert all(in_slot(SQUARE, slot, x) for x in down)
        assert [x for x in down if in_slot(slanted, slot, x)] == [(0, 0), (0, 1)]
        side = [(F(i, 6 * k), F(j, 6)) for i in range(-12, 13) for j in range(-6, 13)]
        assert {x for x in side if in_slot(slanted, slot, x)} == {
            (F(-i, 6 * k), 0) for i in range(7)} | {(F(i - 6, 6 * k), F(i, 6)) for i in range(7)}
    return len(free)


if __name__ == "__main__":
    print("finer steps", test_finer_steps_add_nothing())
    print("single parts", test_single_parts())
    print("single blocks", test_single_blocks())
    test_threads()
    print("threads ok")
    print("pins as polygons", test_pins_as_polygons())
