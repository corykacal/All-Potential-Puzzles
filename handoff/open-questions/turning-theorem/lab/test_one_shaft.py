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


if __name__ == "__main__":
    print("finer steps", test_finer_steps_add_nothing())
    print("single parts", test_single_parts())
    test_threads()
    print("threads ok")
