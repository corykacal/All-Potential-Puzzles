"""Layers of button puzzles: the simple groups inside them, and when a latch is needed.

Run `python -B lab/puzzle_layers.py` for the table in research/universal/layers_of_puzzles.md.
Only the standard library is used. A permutation is a tuple that sends i to p[i].
"""

from __future__ import annotations

import itertools
import math
import random
import sys
from collections import Counter, deque

# ---------------------------------------------------------------- permutations


def then(p, q):
    """First p, then q."""
    return tuple([q[i] for i in p])


def back(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


class Group:
    """A permutation group with a chain of stabilizers (Schreier and Sims).

    `first` lists points that the chain fixes before all others. The chain is found from random
    elements and is then checked completely: every Schreier generator has to sift to the identity.
    """

    def __init__(self, gens, n, first=(), seed=1):
        self.n = n
        self.id = tuple(range(n))
        self.gens = [g for g in dict.fromkeys(gens) if g != self.id]
        self.base = list(first)
        self.strong = [[] for _ in self.base]  # generators added at each level
        self.ways = [{b: self.id} for b in self.base]  # transversals
        rng = random.Random(seed)
        for g in self.gens:
            self._add(g)
        if self.gens:
            pool = (self.gens * (11 // len(self.gens) + 1))[: max(11, len(self.gens))]
            quiet = 0
            steps = 0
            while quiet < 25:
                i, j = rng.sample(range(len(pool)), 2)
                h = pool[j] if rng.random() < 0.5 else back(pool[j])
                pool[i] = then(pool[i], h) if rng.random() < 0.5 else then(h, pool[i])
                steps += 1
                if steps > 60:
                    quiet = 0 if self._add(pool[i]) else quiet + 1
            self._finish()

    def _level_gens(self, k):
        return [g for level in self.strong[k:] for g in level]

    def _grow(self, k):
        gens = self._level_gens(k)
        way = {self.base[k]: self.id}
        queue = deque(way)
        while queue:
            x = queue.popleft()
            for g in gens:
                y = g[x]
                if y not in way:
                    way[y] = then(way[x], g)
                    queue.append(y)
        self.ways[k] = way

    def sift(self, g, k=0):
        while k < len(self.base):
            x = g[self.base[k]]
            if x not in self.ways[k]:
                break
            g = then(g, back(self.ways[k][x]))
            k += 1
        return g, k

    def _add(self, g, k=0):
        g, k = self.sift(g, k)
        if g == self.id:
            return False
        if k == len(self.base):
            self.base.append(next(i for i in range(self.n) if g[i] != i))
            self.strong.append([])
            self.ways.append({})
        self.strong[k].append(g)
        for j in range(k + 1):
            self._grow(j)
        return True

    def _finish(self):
        k = len(self.base) - 1
        while k >= 0:
            again = False
            way = self.ways[k]
            for x in list(way):
                for g in self._level_gens(k):
                    s = then(then(way[x], g), back(way[g[x]]))
                    r, j = self.sift(s, k + 1)
                    if r != self.id:
                        self._add(s, k + 1)
                        again = True
                        break
                if again:
                    break
            k = len(self.base) - 1 if again else k - 1

    def order(self):
        return math.prod(len(w) for w in self.ways)

    def __contains__(self, g):
        return self.sift(g)[0] == self.id

    def fixing(self, k):
        """Generators of the subgroup that fixes the first k points of the base."""
        return self._level_gens(k)

    def orbits(self):
        seen, out = set(), []
        for a in range(self.n):
            if a in seen:
                continue
            orbit, queue = {a}, deque([a])
            while queue:
                x = queue.popleft()
                for g in self.gens:
                    if g[x] not in orbit:
                        orbit.add(g[x])
                        queue.append(g[x])
            seen |= orbit
            out.append(sorted(orbit))
        return out


def blocks(gens, n):
    """The smallest blocks of a transitive group, or None if it is primitive."""
    best = None
    for y in range(1, n):
        up = list(range(n))

        def find(a):
            while up[a] != a:
                up[a] = up[up[a]]
                a = up[a]
            return a

        up[y] = 0
        queue = deque([(0, y)])
        while queue:
            a, b = queue.popleft()
            for g in gens:
                c, d = find(g[a]), find(g[b])
                if c != d:
                    up[d] = c
                    queue.append((g[a], g[b]))
        roots = [find(a) for a in range(n)]
        count = len(set(roots))
        if count > 1 and (best is None or count > best[0]):
            best = (count, roots)
            if count == n // 2:
                break
    if best is None:
        return None
    names = {r: i for i, r in enumerate(dict.fromkeys(best[1]))}
    return [names[r] for r in best[1]]


def primes(n):
    out, p = [], 2
    while n > 1:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1 if p * p <= n else n - p
    return out


def small_degree_factors(group):
    """Simple parts of a primitive group."""
    n, size = group.n, group.order()
    if n <= 4 or (len(primes(n)) == 1 and (n * (n - 1)) % size == 0):
        return [f"Z{p}" for p in primes(size)]  # soluble
    if size == math.factorial(n):
        return ["Z2", f"A{n}"]
    if 2 * size == math.factorial(n):
        return [f"A{n}"]
    # A group of order 60 that equals its own commutator group is A5.
    inner = commutators(group)
    small = inner.order()
    if small == 60 and commutators(inner).order() == 60:
        return [f"Z{p}" for p in primes(size // 60)] + ["A5"]
    # A group on 12 points in which 5 points can go to any 5 places in one way only is M12.
    if n == 12 and size == 95040 and sharply_five(group):
        return ["M12"]
    raise ValueError(f"unknown primitive group of degree {n} and order {size}")


def commutators(group):
    """The normal closure of the commutators of the generators."""
    inner = Group(
        [then(then(back(a), back(b)), then(a, b)) for a in group.gens for b in group.gens], group.n
    )
    while True:
        more = [
            c
            for g in group.gens
            for h in inner.gens
            if (c := then(then(back(g), h), g)) not in inner
        ]
        if not more:
            return inner
        inner = Group(inner.gens + more, group.n)


def sharply_five(group):
    sizes = [len(w) for w in Group(group.gens, 12, first=range(5)).ways]
    return sizes[:5] == [12, 11, 10, 9, 8] and math.prod(sizes) == 95040


def tower(gens, n):
    """The simple parts of a permutation group in the order of its layers.

    First pieces of different kinds are separated. Then the places of the pieces come before what
    happens inside a place. Each entry is (number of things that the layer moves, simple part).
    """
    gens = [g for g in gens if any(i != j for i, j in enumerate(g))]
    if not gens:
        return []
    group = Group(gens, n)
    if all(then(a, b) == then(b, a) for a, b in itertools.combinations(group.gens, 2)):
        return [(n, f"Z{p}") for p in primes(group.order())]
    orbits = [o for o in group.orbits() if len(o) > 1]
    if len(orbits) > 1 or len(orbits[0]) < n:
        orbit = orbits[0]
        name = {x: i for i, x in enumerate(orbit)}
        top = [tuple(name[g[x]] for x in orbit) for g in group.gens]
        chain = Group(group.gens, n, first=orbit)
        return tower(top, len(orbit)) + tower(chain.fixing(len(orbit)), n)
    part = blocks(group.gens, n)
    if part is None:
        return [(n, f) for f in small_degree_factors(group)]
    count = max(part) + 1
    member = [part.index(b) for b in range(count)]
    top = [tuple(part[g[member[b]]] for b in range(count)) for g in group.gens]
    both = [t + tuple(count + j for j in g) for t, g in zip(top, group.gens)]
    chain = Group(both, count + n, first=range(count))
    kernel = [tuple(j - count for j in g[count:]) for g in chain.fixing(count)]
    return tower(top, count) + tower(kernel, n)


def size_of(name):
    kind, k = name[0], int(name[1:])
    if kind == "Z":
        return k
    if kind == "A":
        return math.factorial(k) // 2
    return {"M12": 95040}[name]


def width(names):
    """The fewest positions that the largest layer needs."""
    return max((int(name[1:]) for name in names), default=1)


# ---------------------------------------------------------------- real puzzles


def from_moves(points, moves):
    """Permutations from functions on named points."""
    name = {x: i for i, x in enumerate(points)}
    return [tuple(name[m(x)] for x in points) for m in moves], len(points)


CUBE_FACES = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def face_turner(faces, near, pieces):
    """A solid whose faces turn. A piece is a set of faces that meet. A sticker names a face too."""

    def turn(f):
        ring = [g for g in faces if near(f, g)]
        u = tuple(x - dot(ring[0], f) / dot(f, f) * y for x, y in zip(ring[0], f))
        v = cross(f, u)

        def angle(g):
            a = math.atan2(dot(g, v) / math.sqrt(dot(f, f)), dot(g, u)) % (2 * math.pi)
            return 0 if 2 * math.pi - a < 1e-6 else a

        ring.sort(key=angle)
        go = {g: ring[(i + 1) % len(ring)] for i, g in enumerate(ring)}
        go[f] = f
        return lambda s: (frozenset(go[g] for g in s[0]), go[s[1]]) if f in s[0] else s

    stickers = [(p, f) for p in pieces for f in sorted(p)]
    return from_moves(stickers, [turn(f) for f in faces])


def cube(edges=True):
    near = lambda f, g: dot(f, g) == 0
    corners = [
        frozenset(c)
        for c in itertools.combinations(CUBE_FACES, 3)
        if all(near(a, b) for a, b in itertools.combinations(c, 2))
    ]
    sides = [frozenset(c) for c in itertools.combinations(CUBE_FACES, 2) if near(*c)]
    return face_turner(CUBE_FACES, near, corners + (sides if edges else []))


def megaminx():
    gold = (1 + math.sqrt(5)) / 2
    faces = [
        tuple(round(x, 9) for x in v)
        for a in (1, -1)
        for b in (gold, -gold)
        for v in ((0, a, b), (a, b, 0), (b, 0, a))
    ]
    near = lambda f, g: f != g and abs(dot(f, g) - gold) < 1e-6
    corners = [
        frozenset(c)
        for c in itertools.combinations(faces, 3)
        if all(near(a, b) for a, b in itertools.combinations(c, 2))
    ]
    sides = [frozenset(c) for c in itertools.combinations(faces, 2) if near(*c)]
    return face_turner(faces, near, corners + sides)


def skewb():
    corners = list(itertools.product((1, -1), repeat=3))
    stickers = [(c, f) for c in corners for f in CUBE_FACES if dot(c, f) == 1]
    stickers += [(f, f) for f in CUBE_FACES]

    def turn(a):
        def spin(v):
            # A third of a turn about a: x a1 -> y a2 -> z a3 -> x a1.
            w = (v[2] * a[2], v[0] * a[0], v[1] * a[1])
            return tuple(x * y for x, y in zip(w, a))

        return lambda s: (spin(s[0]), spin(s[1])) if dot(s[0], a) > 0 else s

    return from_moves(stickers, [turn(a) for a in corners if a[0] * a[1] * a[2] == 1])


def pyraminx(tips=False):
    sides = [("edge", frozenset(p), k) for p in itertools.combinations(range(4), 2)
             for k in range(4) if k not in p]
    middles = [("middle", a, k) for a in range(4) for k in range(4) if k != a]
    ends = [("tip", a, k) for a in range(4) for k in range(4) if k != a]

    def turn(a, kinds):
        b, c, d = [x for x in range(4) if x != a]
        go = {a: a, b: c, c: d, d: b}

        def move(s):
            kind, where, k = s
            if kind not in kinds:
                return s
            if kind == "edge":
                return (kind, frozenset(go[x] for x in where), go[k]) if a in where else s
            return (kind, where, go[k]) if where == a else s

        return move

    moves = [turn(a, ("edge", "middle", "tip")) for a in range(4)]
    if tips:
        moves += [turn(a, ("tip",)) for a in range(4)]
    return from_moves(sides + middles + (ends if tips else []), moves)


def sliding(edges, hole):
    """One empty place on a graph. Tokens slide into it. Plays that bring the hole home."""
    near = {}
    for a, b in edges:
        near.setdefault(a, []).append(b)
        near.setdefault(b, []).append(a)
    path, queue = {hole: [hole]}, deque([hole])
    while queue:
        x = queue.popleft()
        for y in near[x]:
            if y not in path:
                path[y] = path[x] + [y]
                queue.append(y)
    spots = [v for v in near if v != hole]

    def tour(walk):
        at = {v: v for v in spots}  # which token stands where
        for a, b in zip(walk, walk[1:]):
            at[a] = at.pop(b)
        where = {t: v for v, t in at.items()}
        return lambda t: where[t]

    walks = [path[a] + path[b][::-1] for a, b in edges]
    return from_moves(spots, [tour(w) for w in walks])


def grid(w, h):
    return [((x, y), (x + 1, y)) for x in range(w - 1) for y in range(h)] + [
        ((x, y), (x, y + 1)) for x in range(w) for y in range(h - 1)
    ]


# Wilson's exception: a ring of six places and one more place between two opposite ones.
WILSON = [(i, (i + 1) % 6) for i in range(6)] + [(0, 6), (6, 3)]


def lights_out(w=5, h=5):
    cells = [(x, y) for x in range(w) for y in range(h)]
    lamps = [(c, b) for c in cells for b in (0, 1)]

    def press(c):
        return lambda s: (s[0], 1 - s[1]) if abs(s[0][0] - c[0]) + abs(s[0][1] - c[1]) <= 1 else s

    return from_moves(lamps, [press(c) for c in cells])


def top_spin(n=20, k=4):
    return from_moves(
        list(range(n)), [lambda x: (x + 1) % n, lambda x: k - 1 - x if x < k else x]
    )


def hungarian_rings(n=20, gap=5):
    """Two rings of n balls that share two places, `gap` steps apart on both rings."""
    left = [("a", i) for i in range(n)]
    right = [("b", i) for i in range(n)]
    right[0], right[gap] = left[0], left[gap]
    go = [{ring[i]: ring[(i + 1) % n] for i in range(n)} for ring in (left, right)]
    points = list(dict.fromkeys(left + right))
    return from_moves(points, [lambda x, g=g: g.get(x, x) for g in go])


def clock():
    """Rubik's Clock. Four pins, nine dials on each side, and the corner dials are shared."""
    dials = [("front", x, y) for x in range(3) for y in range(3)]
    dials += [("rear", x, y) for x in range(3) for y in range(3) if x == 1 or y == 1]
    pins = [(0, 0), (0, 1), (1, 0), (1, 1)]
    shared = {("rear", x, y): ("front", x, y) for x in (0, 2) for y in (0, 2)}
    moves = []
    for side, sign in (("front", 1), ("rear", -1)):
        for r in range(1, 5):
            for chosen in itertools.combinations(pins, r):
                hit = {
                    (side, x + a, y + b) for x, y in chosen for a in (0, 1) for b in (0, 1)
                }
                hit = {shared.get(d, d) for d in hit}
                moves.append(
                    lambda s, hit=hit, sign=sign: (s[0], (s[1] + sign) % 12) if s[0] in hit else s
                )
    return from_moves([(d, h) for d in dials for h in range(12)], moves)


def hanoi(discs, pegs):
    """One button for each pair of pegs. The smaller of the two top discs changes the peg."""
    states = list(itertools.product(range(pegs), repeat=discs))  # the smallest disc comes first

    def button(a, b):
        def move(s):
            for i, p in enumerate(s):
                if p in (a, b):
                    return s[:i] + (a + b - p,) + s[i + 1 :]
            return s

        return move

    return from_moves(states, [button(a, b) for a, b in itertools.combinations(range(pegs), 2)])


def chinese_rings(n):
    """Button one flips the first ring. Button two flips the ring behind the first ring that is on."""
    states = list(itertools.product((0, 1), repeat=n))

    def second(s):
        i = s.index(1) + 1 if 1 in s else n
        return s[:i] + (1 - s[i],) + s[i + 1 :] if i < n else s

    return from_moves(states, [lambda s: (1 - s[0],) + s[1:], second])


def perfect_shuffles(n):
    half = n // 2
    return from_moves(
        list(range(n)),
        [
            lambda i: 2 * i if i < half else 2 * (i - half) + 1,
            lambda i: 2 * i + 1 if i < half else 2 * (i - half),
        ],
    )


def mongean(n=12):
    """Reverse the deck, or deal the cards in turn over and under a new pile."""
    pile = deque()
    for i in range(n):
        pile.append(i) if i % 2 else pile.appendleft(i)
    spot = {c: i for i, c in enumerate(pile)}
    return from_moves(list(range(n)), [lambda i: n - 1 - i, lambda i: spot[i]])


PUZZLES = [
    ("Rubik's Cube", lambda: cube()),
    ("Rubik's 2x2x2, with whole turns", lambda: cube(edges=False)),
    ("Megaminx", megaminx),
    ("Skewb", skewb),
    ("Pyraminx without tips", lambda: pyraminx()),
    ("Pyraminx with tips", lambda: pyraminx(True)),
    ("15 puzzle, hole back home", lambda: sliding(grid(4, 4), (3, 3))),
    ("8 puzzle, hole back home", lambda: sliding(grid(3, 3), (2, 2))),
    ("Wilson's seven places, hole back home", lambda: sliding(WILSON, 0)),
    ("Top Spin, 20 discs", top_spin),
    ("Hungarian Rings, 38 balls", hungarian_rings),
    ("Lights Out 5x5", lights_out),
    ("Chinese rings, 6 rings", lambda: chinese_rings(6)),
    ("Rubik's Clock", clock),
    ("Tower of Hanoi, 4 discs, 3 pegs", lambda: hanoi(4, 3)),
    ("Tower of Hanoi, 3 discs, 4 pegs", lambda: hanoi(3, 4)),
    ("Tower of Hanoi, 2 discs, 5 pegs", lambda: hanoi(2, 5)),
    ("Perfect shuffles of 12 cards", lambda: perfect_shuffles(12)),
    ("Perfect shuffles of 24 cards", lambda: perfect_shuffles(24)),
    ("Perfect shuffles of 52 cards", lambda: perfect_shuffles(52)),
    ("Mongean shuffles of 12 cards", mongean),
]


def describe(names):
    count = Counter(names)
    order = sorted(count, key=lambda f: (-size_of(f), f))
    return " ".join(f + (f"^{count[f]}" if count[f] > 1 else "") for f in order)


def table():
    print(f"{'puzzle':40} {'turns in all':>28}  width  simple parts")
    for name, make in PUZZLES:
        gens, n = make()
        size = Group(gens, n).order()
        parts = [f for _, f in tower(gens, n)]
        assert math.prod(map(size_of, parts)) == size
        print(f"{name:40} {size:>28}  {width(parts):5}  {describe(parts)}")


# ---------------------------------------------------------------- one-way buttons


def loop_lengths(maps, limit=200000):
    """Repeat every sequence of buttons forever. The lengths of the loops that appear.

    A map is a tuple, and None marks a blocked button. Returns None if there are more than `limit`
    different effects of sequences.
    """
    maps = [tuple(m) for m in maps]
    seen, queue, lengths = set(maps), deque(maps), set()
    while queue:
        f = queue.popleft()
        for x in range(len(f)):
            trail, y = {}, x
            while y is not None and y not in trail:
                trail[y] = len(trail)
                y = f[y]
            if y is not None:
                lengths.add(len(trail) - trail[y])
        for m in maps:
            g = tuple([None if y is None else m[y] for y in f])
            if g not in seen:
                if len(seen) >= limit:
                    return None
                seen.add(g)
                queue.append(g)
    return lengths


def latch_only(maps, limit=200000):
    lengths = loop_lengths(maps, limit)
    return None if lengths is None else lengths <= {1}


def needs_latch(maps):
    """Two different positions p and q that one button brings to r, with a way back from r to p."""
    n = len(maps[0])
    reach = []
    for s in range(n):
        seen, queue = {s}, deque([s])
        while queue:
            x = queue.popleft()
            for m in maps:
                if m[x] is not None and m[x] not in seen:
                    seen.add(m[x])
                    queue.append(m[x])
        reach.append(seen)
    for b, m in enumerate(maps):
        for p in range(n):
            for q in range(n):
                if p != q and m[p] is not None and m[p] == m[q] and p in reach[m[p]]:
                    return p, q, m[p], b
    return None


def weights(maps):
    """Counts of hidden copies that make every button one-to-one, or None if no counts do."""
    n = len(maps[0])
    if needs_latch(maps):
        return None
    size = [1] * n
    while True:
        new = list(size)
        for m in maps:
            need = [0] * n
            for p in range(n):
                if m[p] is not None:
                    need[m[p]] += size[p]
            new = [max(a, b) for a, b in zip(new, need)]
        if new == size:
            return size
        size = new


def tilt_board(w, h, walls):
    """One marble on a board. Each button tilts the board, and the marble rolls until it stops."""
    cells = [(x, y) for y in range(h) for x in range(w) if (x, y) not in walls]
    maps = []
    for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):

        def roll(c, dx=dx, dy=dy):
            while (c[0] + dx, c[1] + dy) in name:
                c = (c[0] + dx, c[1] + dy)
            return c

        name = {c: i for i, c in enumerate(cells)}
        maps.append(tuple(name[roll(c)] for c in cells))
    return maps, cells


def ratchet(n):
    return [tuple(min(i + 1, n - 1) for i in range(n))]


def slider(n, blocked):
    """A slider with n stops. At the end a push is blocked, or it does nothing."""
    end = (lambda i: None) if blocked else (lambda i: i)
    return [
        tuple(i + 1 if i + 1 < n else end(i) for i in range(n)),
        tuple(i - 1 if i else end(i) for i in range(n)),
    ]


def code_lock(code, keys):
    """A lock that starts again after a wrong key. The last position is open and stays open."""
    k = len(code)
    return [
        tuple(k if i == k else i + 1 if code[i] == key else int(code[0] == key) for i in range(k + 1))
        for key in range(keys)
    ]


def home_buttons(near):
    """Buttons for a connected reversible puzzle whose moves have no names.

    `near[x]` lists the neighbors of x. Positions are doubled first if they have no two colours.
    One edge is home. One button sends every position one step home, and the two ends of the edge
    change places. For every move from x to y there is one more button. It makes this move at x and
    sends every other position home. Returns the buttons and the position that each place shows.
    """
    n = len(near)
    color, queue = {0: 0}, deque([0])
    while queue:
        x = queue.popleft()
        for y in near[x]:
            if y not in color:
                color[y] = 1 - color[x]
                queue.append(y)
    shows = list(range(n))
    if any(color[x] == color[y] for x in range(n) for y in near[x]):
        near = [[y + n for y in near[x]] for x in range(n)] + [list(near[x]) for x in range(n)]
        shows = shows * 2
    r, c = 0, near[0][0]
    home, queue = {r: c, c: r}, deque([r, c])
    while queue:
        x = queue.popleft()
        for y in near[x]:
            if y not in home:
                home[y] = x
                queue.append(y)
    base = [home[x] for x in range(len(near))]
    buttons = {tuple(base)}
    for x in range(len(near)):
        for y in near[x]:
            buttons.add(tuple(y if z == x else base[z] for z in range(len(near))))
    return sorted(buttons), shows


if __name__ == "__main__":
    table()
    sys.stdout.flush()
