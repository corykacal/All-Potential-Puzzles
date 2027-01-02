"""Hidden information with loose parts. See research/universal/hidden_loose.md.

Everything but check 5 is exact. Parts are rectangles on a fine grid that slide by one
grid unit at a time, with play of whole units. For sliding solids this is the
same as continuous sliding (proofs/GridMotion.lean).

1. Three doors. For every pair of secrets it follows all records that one box
   can give and compares them with the other box, with every play of every part.
2. Passage gates. A plug in a room with two necks blocks the passage exactly
   while the room is shorter than runner and plug together.
3. Slot. The mirror image of a box does not keep its secret.
4. Two stations. Equal stops at two places of one plate give the same records
   when parts only slide, and not when one pocket has more play or the plate
   may turn.
5. Turning. A square plug is pushed and turned at random and never sinks far
   into the neck, and a small turn tells two stops at different places apart.
   This is a test with floating point numbers and proves nothing.
6. Puzzles. For random puzzles with a hidden state it compares what a player
   can know in the puzzle and in the map of homes and gates, and the least
   number of commands that is enough for every secret.

Run: python3 -B lab/hidden_loose.py
"""
from __future__ import annotations

import itertools
import math
import random
from collections import deque
from fractions import Fraction
from functools import lru_cache

STEPS = [(1, 0), (-1, 0), (0, 1), (0, -1)]


class Box:
    """A box for one secret. `hidden` lists all hidden positions and `legal`
    tells which pairs of a visible and a hidden position have no overlap."""

    def __init__(self, hidden, legal, near):
        self.hidden, self.near = list(hidden), near
        self.legal = lru_cache(None)(legal)
        self.parts = lru_cache(None)(self._parts)

    def _parts(self, v):
        """Classes of hidden positions that join while the visible part rests."""
        left = {h for h in self.hidden if self.legal(v, h)}
        out = {}
        while left:
            start = left.pop()
            seen, queue = {start}, deque([start])
            while queue:
                h = queue.popleft()
                for k in self.near(h):
                    if k in left:
                        left.discard(k)
                        seen.add(k)
                        queue.append(k)
            group = frozenset(seen)
            for h in group:
                out[h] = group
        return out

    def spread(self, v, hs):
        """All hidden positions reached from `hs` while the visible part rests."""
        parts = self.parts(v)
        return frozenset().union(*(parts[h] for h in hs)) if hs else frozenset()

    def start(self, v):
        return frozenset(self.parts(v))

    def went(self, v, w, hs):
        return self.spread(w, [h for h in hs if self.legal(w, h)])

    def stuck(self, v, w, hs):
        """Hidden positions from which nothing lets the push from v to w go on."""
        parts = self.parts(v)
        return frozenset(h for h in hs if not any(self.legal(w, k) for k in parts[h]))


def compare(a, b, v0, pushes, allowed):
    """Follow every record of pushes in `allowed` in both boxes. Returns the
    number of situations, or a shortest record that only one box can give."""
    first = (v0, a.start(v0), b.start(v0))
    seen, queue = {first: None}, deque([first])

    def record(node, last):
        out = [last]
        while seen[node]:
            node, e = seen[node]
            out.append(e)
        return out[::-1]

    while queue:
        node = queue.popleft()
        v, ha, hb = node
        for w in pushes(v):
            if not allowed(v, w):
                continue
            for word, to in (("went", w), ("stuck", v)):
                ka = getattr(a, word)(v, w, ha)
                kb = getattr(b, word)(v, w, hb)
                if bool(ka) != bool(kb):
                    return record(node, (word, v, w, "first" if ka else "second"))
                nxt = (to, ka, kb)
                if ka and nxt not in seen:
                    seen[nxt] = (node, (word, v, w))
                    queue.append(nxt)
    return len(seen)


def cells(x0, y0, x1, y1):
    return {(x, y) for x in range(x0, x1) for y in range(y0, y1)}


def square(side, at):
    return cells(at[0], at[1], at[0] + side, at[1] + side)


def overlap(p, v, q, h):
    return v[0] < h[0] + q and h[0] < v[0] + p and v[1] < h[1] + q and h[1] < v[1] + p


def reach(side, start, free, blocked=lambda at: False):
    """All places of a square that slides in the free cells."""
    ok = lambda at: square(side, at) <= free and not blocked(at)
    assert ok(start)
    seen, queue = {start}, deque([start])
    while queue:
        x, y = queue.popleft()
        for dx, dy in STEPS:
            k = (x + dx, y + dy)
            if k not in seen and ok(k):
                seen.add(k)
                queue.append(k)
    return seen


# ---------------------------------------------------------------- three doors

class Doors:
    """A ring corridor of width w with three rooms. p and q are the sides of the
    runner and the plugs, d is the side of a chamber and n the length of a neck.
    Door 0 and 1 are above the ring and door 2 is below it."""

    def __init__(self, p=3, w=4, q=5, d=6, n=3):
        assert p <= w < q <= d < p + q and (d - w) % 2 == 0
        self.p, self.q, e = p, q, (d - w) // 2
        wide, high = 6 * w, 3 * w + 2
        self.ring = cells(0, 0, wide, high) - cells(w, w, wide - w, high - w)
        self.chambers, self.rooms, self.homes = [], [], []
        for x, up in ((w, True), (wide - 2 * w, True), ((wide - w) // 2, False)):
            y = high + n if up else -n - d
            self.chambers.append((x - e, y))
            room = cells(x - e, y, x - e + d, y + d)
            room |= cells(x, high, x + w, high + n) if up else cells(x, -n, x + w, 0)
            self.rooms.append(room)
            self.homes.append((x, high - w if up else 0))
        self.d = d
        self.free = self.ring.union(*self.rooms)
        assert sum(map(len, [self.ring] + self.rooms)) == len(self.free)
        self.places = [reach(q, c, self.free) for c in self.chambers]

    def box(self, s):
        """The box in which door s is open. The other two rooms hold loose plugs."""
        places = [sorted(self.places[j]) for j in range(3) if j != s]
        runner = lru_cache(None)(lambda v: square(self.p, v) <= self.free)

        def legal(v, h):
            return runner(v) and not any(overlap(self.p, v, self.q, k) for k in h)

        def near(h):
            for i, (x, y) in enumerate(h):
                for dx, dy in STEPS:
                    yield h[:i] + ((x + dx, y + dy),) + h[i + 1:]

        return Box(itertools.product(*places), legal, near)

    def enters(self, v, j):
        return bool(square(self.p, v) & self.rooms[j])

    def inside(self, v, j):
        x, y = self.chambers[j]
        return square(self.p, v) <= cells(x, y, x + self.d, y + self.d)


def grid_pushes(v):
    return [(v[0] + dx, v[1] + dy) for dx, dy in STEPS]


def check_three_doors(*sizes):
    """Returns the number of situations compared for each pair of secrets."""
    D = Doors(*sizes)
    slack = D.d - D.q + 1
    for (x, y), places in zip(D.chambers, D.places):
        assert places == {(x + a, y + b) for a in range(slack) for b in range(slack)}
    boxes = [D.box(s) for s in range(3)]
    counts = []
    for s, t in itertools.combinations(range(3), 2):
        # The rules answer alike for s and t about the third door only.
        n = compare(boxes[s], boxes[t], D.homes[0], grid_pushes,
                    lambda v, w: not D.enters(w, s) and not D.enters(w, t))
        assert isinstance(n, int), n
        counts.append(n)
        told = compare(boxes[s], boxes[t], D.homes[0], grid_pushes, lambda v, w: True)
        assert isinstance(told, list)
        assert any(D.enters(e[2], s) or D.enters(e[2], t) for e in told)
    for s in range(3):
        first = (D.homes[0], boxes[s].start(D.homes[0]))
        seen, queue = {first}, deque([first])
        while queue:
            v, h = queue.popleft()
            for w in grid_pushes(v):
                k = boxes[s].went(v, w, h)
                if k and (w, k) not in seen:
                    seen.add((w, k))
                    queue.append((w, k))
        for j in range(3):
            assert any(D.inside(v, j) for v, _ in seen) == (j == s)
            assert any(D.enters(v, j) for v, _ in seen)
    return counts


# --------------------------------------------------------------- passage gate

def passes(p, w, q, d, n, plug):
    """Does a runner pass a room with two necks? The room may hold a plug."""
    x0 = (d - w) // 2
    free = cells(0, 0, d, d) | cells(x0, -n - p, x0 + w, 0) | cells(x0, d, x0 + w, d + n + p)
    start, goal = (x0, -n - p), d + n
    plugs = reach(q, (0, 0), free) if plug else {None}
    if plug:
        assert all(0 <= y <= d - q for _, y in plugs), "the plug got out"
    ok = lambda v, h: square(p, v) <= free and (h is None or not overlap(p, v, q, h))
    first = (start, next(iter(plugs)) if not plug else (0, 0))
    seen, queue = {first}, deque([first])
    while queue:
        v, h = queue.popleft()
        if v[1] == goal:
            return True
        nxt = [(k, h) for k in grid_pushes(v)]
        if h is not None:
            nxt += [(v, k) for k in grid_pushes(h) if k in plugs]
        for s in nxt:
            if s not in seen and ok(*s):
                seen.add(s)
                queue.append(s)
    return False


def check_passages():
    count = through = 0
    for p, w, q, d in itertools.product(range(1, 4), range(1, 6), range(1, 7), range(1, 9)):
        if not p <= w < q <= d or (d - w) % 2:
            continue
        assert passes(p, w, q, d, 2, False)
        open_ = passes(p, w, q, d, 2, True)
        if d < p + q:
            assert not open_
            count += 1
        else:
            through += open_
    assert through
    return count, through


# ----------------------------------------------------------------- the mirror

def slot(right):
    def legal(x, y):
        return -1 <= x <= 1 and (x + 5 <= y if right else y + 5 <= x)
    return Box([4, 5] if right else [-5, -4], legal, lambda y: [y - 1, y + 1])


def check_slot():
    told = compare(slot(True), slot(False), 0, lambda x: [x - 1, x + 1], lambda v, w: True)
    assert isinstance(told, list) and len(told) == 1
    # The mirrored record belongs to the mirrored secret.
    flip = Box([4, 5], lambda x, y: slot(False).legal(-x, -y), lambda y: [y - 1, y + 1])
    same = compare(slot(True), flip, 0, lambda x: [x - 1, x + 1], lambda v, w: True)
    assert isinstance(same, int)
    return told


# --------------------------------------------------------------- two stations

def stations(left, play=((0, 1), (0, 1)), spread=None):
    """A plate with two tips 14 apart slides in a frame with one unit of play
    sideways. A loose block lies under the left or the right tip. Positions are
    shifts. The tips are 2 wide and 3 deep, the block is 4 wide and 2 high, and
    its floor is 7 below the tips at the start. `spread` changes the play under
    the right tip."""
    o = 0 if left else 14
    xs, ys = play if left or spread is None else spread
    tips = [(0, 2), (14, 16)]

    def legal(v, h):
        if not (0 <= v[0] <= 1 and -7 <= v[1] <= 0):
            return False
        x0, x1, y0, y1 = o - 1 + h[0], o + 3 + h[0], -7 + h[1], -5 + h[1]
        return all(a + v[0] >= x1 or b + v[0] <= x0 or v[1] >= y1 or v[1] + 3 <= y0
                   for a, b in tips)

    hidden = [(x, y) for x in range(xs[0], xs[1] + 1) for y in range(ys[0], ys[1] + 1)]
    return Box(hidden, legal, grid_pushes)


def check_stations():
    free = lambda v, w: True
    same = compare(stations(True), stations(False), (0, 0), grid_pushes, free)
    assert isinstance(same, int), same
    told = compare(stations(True), stations(False, spread=((0, 1), (1, 2))), (0, 0), grid_pushes, free)
    assert isinstance(told, list)
    # A turn by a small exact angle about the blocked tip. The other tip goes lower.
    lowest = -5
    for n in (10, 100, 1000):
        t = Fraction(1, n)
        c, s = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
        left = (Fraction(1), Fraction(lowest))
        right = (left[0] + 14 * c, left[1] - 14 * s)
        assert left[1] >= lowest > right[1]
    return same, told


# -------------------------------------------------------------------- turning

def in_room(x, y):
    """Chamber of side 6 over a neck of width 4. The neck goes down without end."""
    return 0 <= x <= 6 and 0 <= y <= 6 or 1 <= x <= 5 and y <= 0


def turned_square(cx, cy, turn, side):
    c, s, h = math.cos(turn), math.sin(turn), side / 2
    return [(cx + c * a - s * b, cy + s * a + c * b) for a, b in ((-h, -h), (h, -h), (h, h), (-h, h))]


def lowest_corner(steps=60000, seed=3):
    """Shake a square plug of side 5 and pull it down. Returns its lowest point."""
    rng = random.Random(seed)
    low = 6.0
    for _ in range(3):
        at = (3.0, 3.0, 0.0)
        for _ in range(steps):
            size = 10 ** rng.uniform(-4, -.5)
            new = (at[0] + rng.gauss(0, size), at[1] + rng.gauss(0, size) - .1 * size,
                   at[2] + rng.gauss(0, size))
            v = turned_square(*new, 5)
            if all(in_room(a[0] + t / 12 * (b[0] - a[0]), a[1] + t / 12 * (b[1] - a[1]))
                   for a, b in zip(v, v[1:] + v[:1]) for t in range(12)):
                at = new
                low = min(low, min(y for _, y in v))
    return low


def told_apart(count=5000, seed=4):
    """Two stops at random places with the same random normal. Returns how often
    the turn from the proof frees the part from one and runs into the other."""
    rng = random.Random(seed)
    cross = lambda a, b: [a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3)]
    dot = lambda a, b: sum(x * y for x, y in zip(a, b))
    good = total = 0
    while total < count:
        x1, x2, n = ([rng.gauss(0, 1) for _ in range(3)] for _ in range(3))
        size = math.sqrt(dot(n, n))
        n = [a / size for a in n]
        m = cross([a - b for a, b in zip(x1, x2)], n)
        if dot(m, m) < .01:
            continue
        total += 1
        w = [2 * a / dot(m, m) for a in m]
        lift = 1 - dot(n, cross(w, x1))
        angle = math.sqrt(dot(w, w))
        k, t = [a / angle for a in w], 1e-5 * angle
        moved = []
        for x in (x1, x2):
            kx, kd = cross(k, x), dot(k, x)
            turned = [x[i] * math.cos(t) + kx[i] * math.sin(t) + k[i] * kd * (1 - math.cos(t))
                      for i in range(3)]
            moved.append(dot(n, [turned[i] - x[i] + 1e-5 * lift * n[i] for i in range(3)]))
        good += moved[0] > 0 > moved[1]
    return good, total


def check_turning():
    low = lowest_corner()
    assert -2 < low < 0
    good, total = told_apart()
    assert good == total
    return low, total


# -------------------------------------------------------------------- puzzles

class Puzzle:
    """States 0..n-1. Command a is allowed in the states in ok[a] and act[a] is
    an exchange of all states that extends it."""

    def __init__(self, ok, act):
        self.ok, self.act = ok, act
        self.n = len(act[0])
        self.inv = [tuple(p.index(q) for q in range(self.n)) for p in act]


def random_puzzle(rng, n, k):
    act = []
    for _ in range(k):
        p = list(range(n))
        rng.shuffle(p)
        act.append(tuple(p))
    ok = [frozenset(q for q in range(n) if rng.random() < .6) for _ in range(k)]
    return Puzzle(ok, act)


def split(test, g, b):
    yes = frozenset(s for s in b if test(g[s]))
    return yes, b - yes


def puzzle_knowledge(z):
    """All pairs (commands made, secrets left) in the puzzle."""
    g0 = tuple(range(z.n))
    seen, queue = {(g0, frozenset(g0))}, deque([(g0, frozenset(g0))])
    while queue:
        g, b = queue.popleft()
        for a in range(len(z.act)):
            yes, no = split(lambda q: q in z.ok[a], g, b)
            nxt = [(tuple(z.act[a][q] for q in g), yes), (g, no)]
            yes, no = split(lambda q: z.inv[a][q] in z.ok[a], g, b)
            nxt += [(tuple(z.inv[a][q] for q in g), yes), (g, no)]
            for s in nxt:
                if s[1] and s not in seen:
                    seen.add(s)
                    queue.append(s)
    return seen


def runner_knowledge(z):
    """All pairs (home, secrets left) for a runner among homes and gates. A
    gate is open for the secrets s with g(s) allowed."""
    g0 = tuple(range(z.n))
    seen, queue = {(g0, None, frozenset(g0))}, deque([(g0, None, frozenset(g0))])
    while queue:
        g, a, b = queue.popleft()
        if a is None:
            nxt = []
            for c in range(len(z.act)):
                for h in (g, tuple(z.inv[c][q] for q in g)):
                    yes, no = split(lambda q: q in z.ok[c], h, b)
                    nxt += [(h, c, yes), (g, None, no)]
        else:
            nxt = [(g, None, b), (tuple(z.act[a][q] for q in g), None, b)]
        for s in nxt:
            if s[2] and s not in seen:
                seen.add(s)
                queue.append(s)
    return {(g, b) for g, a, b in seen if a is None}


def least_cost(nodes, moves, won):
    """Least cost that is enough for every secret. `moves` gives for a node a
    list of (price, answers), and every possible answer has to be survived."""
    value = {x: 0 if won(x) else None for x in nodes}
    best = lambda ys: max((value[y] is None, value[y] or 0) for y in ys)
    for _ in range(len(nodes) + 1):
        changed = False
        for x in nodes:
            for price, ys in moves(x):
                none, v = best(ys)
                if not none and (value[x] is None or v + price < value[x]):
                    value[x] = v + price
                    changed = True
        if not changed:
            return value
    raise RuntimeError


def puzzle_cost(z, start, goal):
    """Commands cost 1. Feeling whether a command is allowed is free."""
    g0 = tuple(range(z.n))

    def moves(x):
        g, b = x
        out = []
        for a in range(len(z.act)):
            for test, act in ((lambda q: q in z.ok[a], z.act[a]),
                              (lambda q: z.inv[a][q] in z.ok[a], z.inv[a])):
                yes, no = split(test, g, b)
                if yes and no:
                    out.append((0, [(g, yes), (g, no)]))
                elif yes:
                    out.append((1, [(tuple(act[q] for q in g), b)]))
        return out

    nodes = closure((g0, start), moves)
    return least_cost(nodes, moves, lambda x: all(x[0][s] in goal for s in x[1]))[(g0, start)]


def runner_cost(z, start, goal):
    """A corridor for every gate (g, a) with a room at each end. Only the middle
    between the two rooms is measured."""
    g0 = tuple(range(z.n))

    def moves(x):
        g, at, b = x
        out = []
        if at is None:
            for a in range(len(z.act)):
                for h, end in ((g, 0), (tuple(z.inv[a][q] for q in g), 1)):
                    yes, no = split(lambda q: q in z.ok[a], h, b)
                    out.append((0, [y for y in ((h, (a, end), yes), (g, None, no)) if y[2]]))
        else:
            a, end = at
            far = tuple(z.act[a][q] for q in g)
            out.append((1, [(g, (a, 1 - end), b)]))
            out.append((0, [(far if end else g, None, b)]))
        return out

    nodes = closure((g0, None, start), moves)
    return least_cost(nodes, moves, lambda x: x[1] is None and all(x[0][s] in goal for s in x[2]))[
        (g0, None, start)]


def closure(first, moves):
    seen, queue = {first}, deque([first])
    while queue:
        for _, ys in moves(queue.popleft()):
            for y in ys:
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
    return seen


def check_puzzles(count=300, seed=1):
    rng = random.Random(seed)
    finite = 0
    for _ in range(count):
        n = rng.randint(2, 4)
        z = random_puzzle(rng, n, rng.randint(1, 2))
        assert puzzle_knowledge(z) == runner_knowledge(z)
        start = frozenset(q for q in range(n) if rng.random() < .7) or frozenset([0])
        goal = frozenset(q for q in range(n) if rng.random() < .5)
        a, b = puzzle_cost(z, start, goal), runner_cost(z, start, goal)
        assert a == b, (z.ok, z.act, start, goal, a, b)
        finite += a is not None and a > 0
    return count, finite


if __name__ == "__main__":
    for sizes in ((3, 4, 5, 6, 3), (2, 4, 5, 6, 3), (4, 5, 6, 7, 3), (5, 6, 8, 10, 4)):
        print("three doors", sizes, "situations for the pairs of secrets", check_three_doors(*sizes))
    print("passage gates (shut, and let through when too long)", check_passages())
    print("slot: one push tells", check_slot())
    print("two stations: situations, and what more play tells", check_stations())
    print("turning: lowest point of the plug, and stops told apart", check_turning())
    print("puzzles compared, with positive finite cost", check_puzzles())
