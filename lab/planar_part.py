"""One plate that slides in a plane, and a controller on tracks.

A plan is a rectangle of grid points with some single points marked as rooms and three families of
outlines (pages). At home the plate point X stands on any point that is not a room. A page can be
turned only while X stands on its outline. On a turned page X moves inside the outline, rooms
included. The controller is a slider on a Y-shaped track, or two straight bars, or three straight
bars that need only simple pins. Poses, legal steps and filled squares are listed here, together with
the compiler from a presentation to a plan. Standard library only.

    python -B lab/planar_part.py              prints the three-room puzzle and a table of examples
"""
from collections import deque, namedtuple
from itertools import combinations, product

Plan = namedtuple("Plan", "width height rooms pages")
ARMS = (0, 1, 2)


# ------------------------------------------------------------------ plans

def disc(*rectangles):
    """Outline and area (grid points) of a union of rectangles (x0, y0, x1, y1)."""
    area, squares = set(), set()
    for x0, y0, x1, y1 in rectangles:
        area |= set(product(range(x0, x1 + 1), range(y0, y1 + 1)))
        squares |= set(product(range(x0, x1), range(y0, y1)))
    inner = {(x, y) for x, y in area
             if all((x - a, y - b) in squares for a in (0, 1) for b in (0, 1))}
    return frozenset(area - inner), frozenset(area)


def sphere_plan():
    """No room and one page that covers the whole board."""
    return Plan(3, 3, frozenset(), ([disc((0, 0, 2, 2))], [], []))


def three_rooms():
    """Rooms A, B, C and pages AB, AC, BC: the projective plane on a five by five board."""
    a, b, c = (1, 1), (3, 1), (1, 3)
    return Plan(5, 5, frozenset((a, b, c)),
                ([disc((0, 0, 4, 2))], [disc((0, 0, 2, 4))], [disc((2, 0, 4, 4), (0, 2, 4, 4))]))


def compile_words(generators, words):
    """Plan for the presentation with generators 1..generators and words over +-i.

    Row i holds rooms 0, 1, 2, ... which stand for x_i, its inverse, x_i, ... Pages 0 and 1 join
    neighboring rooms of a row. Page 2 has one comb per word. Its teeth come down through even gaps.
    """
    words = [list(w) for w in words]
    slots, slot = [], 0
    for w in words:
        here = []
        for letter in w:
            if letter < 0 and slot == 0:
                slot = 1
            here.append(slot)
            slot += 1
        if not w:
            here.append(slot)
            slot += 1
        slots.append(here)
    count = max(1, 2 * slot)
    row = lambda i: 4 * (generators - i) + 2
    bus = row(1) + 3 if generators else 1
    rooms = {(4 * k + 4, row(i)) for i in range(1, generators + 1) for k in range(count)}
    pages = ([], [], [])
    for i in range(1, generators + 1):
        for k in range(count - 1):
            pages[k % 2].append(disc((4 * k + 3, row(i) - 1, 4 * k + 9, row(i) + 1)))
    for w, here in zip(words, slots):
        parts = [(8 * here[0] + 1, bus, 8 * here[-1] + 3, bus + 2)]
        for letter, k in zip(w, here):
            g, y = 8 * k, row(abs(letter))
            parts.append((g + 1, y - 1, g + 3, bus + 2))
            parts.append((g + 1, y - 1, g + 5, y + 1) if letter > 0 else (g - 1, y - 1, g + 3, y + 1))
        pages[2].append(disc(*parts))
    return Plan(4 * count + 3, bus + 4, frozenset(rooms), pages)


def check_plan(plan):
    """The grid conditions used in the proof. Returns nothing, raises AssertionError on failure."""
    board = set(product(range(plan.width), range(plan.height)))
    assert plan.rooms <= board
    near = lambda p: {(p[0] + a, p[1] + b) for a in (-1, 0, 1) for b in (-1, 0, 1)}
    for p in plan.rooms:
        assert near(p) <= board and near(p) & plan.rooms == {p}
    for family in plan.pages:
        seen = set()
        for outline, area in family:
            assert area <= board and not outline & plan.rooms
            assert not seen & set().union(*(near(p) for p in area))
            seen |= area
            step = lambda p: {(p[0] + 1, p[1]), (p[0] - 1, p[1]), (p[0], p[1] + 1), (p[0], p[1] - 1)}
            assert all(len(step(p) & outline) == 2 for p in outline)
            start = next(iter(outline))
            reach, stack = {start}, [start]
            while stack:
                for q in step(stack.pop()) & outline - reach:
                    reach.add(q)
                    stack.append(q)
            assert reach == outline
            squares = [p for p in area if {(p[0] + 1, p[1]), (p[0], p[1] + 1), (p[0] + 1, p[1] + 1)} <= area]
            assert not any({p, (p[0] + 1, p[1]), (p[0], p[1] + 1), (p[0] + 1, p[1] + 1)} <= outline
                           for p in squares)
            edges = sum(((p[0] + a, p[1] + b) in area) for p in area for a, b in ((1, 0), (0, 1)))
            assert len(area) - edges + len(squares) == 1


# ------------------------------------------------------------------ controllers

class Star:
    """A slider on a track with three arms of length two."""
    name = "one slider on a Y-shaped track"

    def __init__(self):
        self.need = {"home": {"hall"}}
        self.cells = {0: [("home",)], 1: [], 2: [], 3: []}
        for a in ARMS:
            self.need[a, 1], self.need[a, 2] = {("on", a)}, {("in", a)}
            self.cells[0] += [((a, 1),), ((a, 2),)]
            self.cells[1] += [("home", (a, 1)), ((a, 1), (a, 2))]
        self.home, self.ends = "home", [(a, 2) for a in ARMS]

    def boundary(self, cell):
        return [] if len(cell) == 1 else [(1, (cell[1],)), (-1, (cell[0],))]

    def corners(self, cell):
        return cell


class Bars:
    """Straight bars. needs[b][k] is what bar b asks of X at station k, pairs[a, b] the allowed pairs."""

    def __init__(self, name, needs, pairs, home, ends):
        self.name, self.needs, self.pairs, self.home, self.ends = name, needs, pairs, home, ends
        ok = lambda c: all((c[a], c[b]) in allowed for (a, b), allowed in pairs.items())
        points = [c for c in product(*(sorted(n) for n in needs)) if ok(c)]
        self.need = {c: set().union(*(needs[b][k] for b, k in enumerate(c))) for c in points}
        self.cells = {d: [] for d in range(4)}
        for c in points:
            for d in range(len(needs) + 1):
                for moving in combinations(range(len(needs)), d):
                    if all(p in self.need for p in self.corners((c, moving))):
                        self.cells[d].append((c, moving))

    def corners(self, cell):
        c, moving = cell
        return [tuple(k + (b in on) for b, k in enumerate(c))
                for r in range(len(moving) + 1) for on in combinations(moving, r)]

    def boundary(self, cell):
        c, moving = cell
        out = []
        for n, b in enumerate(moving):
            rest = moving[:n] + moving[n + 1:]
            out.append(((-1) ** n, (tuple(k + (a == b) for a, k in enumerate(c)), rest)))
            out.append((-(-1) ** n, (c, rest)))
        return out


def two_bars():
    """Two straight bars s and t. Three arms in one flat maze for the pair (s, t)."""
    maze = {(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (-1, 0), (-2, 0), (-2, 1),
            (0, 1), (0, 2), (0, 3), (1, 3)}
    s = {-2: {("in", 1)}, -1: {("on", 1)}, 0: {"hall"}, 1: set(), 2: {("on", 0)}, 3: {("in", 0)}}
    t = {0: {"hall"}, 1: set(), 2: {("on", 2)}, 3: {("in", 2)}}
    return Bars("two straight bars", [s, t], {(0, 1): maze}, (0, 0), [(3, 1), (-2, 1), (1, 3)])


def three_bars():
    """Three straight bars s, t, u. For every X each bar is allowed a single interval of stations."""
    s = {-2: {("on", 1)}, -1: {("in", 1)}, 0: set(), 1: {("in", 0)}, 2: {("on", 0)}}
    t = {0: {"hall"}, 1: {"hall"}, 2: set()}
    u = {0: set(), 1: set(), 2: {("in", 2)}, 3: {("on", 2)}}
    st = {(i, 0) for i in s} | {(i, 1) for i in (-2, 0, 2)} | {(i, 2) for i in s}
    su = {(i, 0) for i in (-2, -1, 1, 2)} | {(i, 1) for i in s} | {(0, 2), (0, 3)}
    tu = {(0, k) for k in u} | {(1, 0), (1, 3)} | {(2, 0), (2, 2), (2, 3)}
    return Bars("three straight bars", [s, t, u], {(0, 1): st, (0, 2): su, (1, 2): tu},
                (0, 0, 1), [(1, 2, 0), (-1, 2, 0), (0, 2, 2)])


CONTROLLERS = {"star": Star, "two": two_bars, "three": three_bars}


# ------------------------------------------------------------------ the complex of legal motions

class Machine:
    """All poses (X, c) and all unit cells whose corners are legal."""

    def __init__(self, plan, controller):
        self.plan, self.controller = plan, controller
        board = set(product(range(plan.width), range(plan.height)))
        rule = {"hall": board - plan.rooms}
        for a in ARMS:
            rule["on", a] = set().union(*(o for o, _ in plan.pages[a]))
            rule["in", a] = set().union(*(r for _, r in plan.pages[a]))
        self.allowed = {c: board.intersection(*(rule[n] for n in need))
                        for c, need in controller.need.items()}
        self.poses = {(x, c) for c, where in self.allowed.items() for x in where}
        self.cells = {d: [] for d in range(6)}
        shapes = ((0, 0), (1, 0), (0, 1), (1, 1))
        for d, family in controller.cells.items():
            for cell in family:
                where = set.intersection(*(self.allowed[c] for c in controller.corners(cell)))
                for x, y in where:
                    for dx, dy in shapes:
                        if {(x + dx, y), (x, y + dy), (x + dx, y + dy)} <= where:
                            self.cells[d + dx + dy].append(((x, y, dx, dy), cell))

    def boundary(self, cell):
        (x, y, dx, dy), c = cell
        out = []
        if dx:
            out += [(1, ((x + 1, y, 0, dy), c)), (-1, ((x, y, 0, dy), c))]
        if dy:
            sign = -1 if dx else 1
            out += [(sign, ((x, y + 1, dx, 0), c)), (-sign, ((x, y, dx, 0), c))]
        sign = (-1) ** (dx + dy)
        return out + [(sign * e, ((x, y, dx, dy), f)) for e, f in self.controller.boundary(c)]

    def euler(self):
        return sum((-1) ** d * len(v) for d, v in self.cells.items())

    def ends(self, edge):
        """Start and end pose of an edge."""
        (x, y, dx, dy), c = edge
        if dx or dy:
            return ((x, y), self.controller.corners(c)[0]), ((x + dx, y + dy), self.controller.corners(c)[0])
        a, b = (f for _, f in reversed(self.controller.boundary(c)))
        return ((x, y), self.controller.corners(a)[0]), ((x, y), self.controller.corners(b)[0])

    def components(self):
        near = {p: [] for p in self.poses}
        for e in self.cells[1]:
            a, b = self.ends(e)
            near[a].append(b)
            near[b].append(a)
        left, count = set(self.poses), 0
        while left:
            stack = [left.pop()]
            count += 1
            while stack:
                for q in near[stack.pop()]:
                    if q in left:
                        left.remove(q)
                        stack.append(q)
        return count


def betti(machine, p):
    """Betti numbers over the field with p elements, by reduction of the boundary columns."""
    ranks, cleared = {0: 0}, set()
    for d in range(1, 6):
        order = {c: n for n, c in enumerate(machine.cells[d - 1])}
        pivots = {}
        for cell in machine.cells[d]:
            column = {}
            for sign, face in machine.boundary(cell):
                n = order[face]
                column[n] = (column.get(n, 0) + sign) % p
            column = {n: v for n, v in column.items() if v}
            while column:
                low = max(column)
                other = pivots.get(low)
                if other is None:
                    scale = pow(column[low], -1, p)
                    pivots[low] = {n: v * scale % p for n, v in column.items()}
                    break
                factor = column[low]
                for n, v in other.items():
                    value = (column.get(n, 0) - factor * v) % p
                    if value:
                        column[n] = value
                    else:
                        column.pop(n, None)
        ranks[d] = len(pivots)
    ranks[6] = 0
    return [len(machine.cells[d]) - ranks[d] - ranks[d + 1] for d in range(6)]


# ------------------------------------------------------------------ the group of closed motions

def free_reduce(word):
    out = []
    for a in word:
        if out and out[-1] == -a:
            out.pop()
        else:
            out.append(a)
    return out


def fundamental_group(machine, base):
    """Presentation read from the list of poses. Returns generators, relators and a map step -> word."""
    near = {p: [] for p in machine.poses}
    number = {}
    for n, e in enumerate(machine.cells[1], 1):
        a, b = machine.ends(e)
        near[a].append((b, n))
        near[b].append((a, -n))
        number[a, b], number[b, a] = n, -n
    value = {}
    seen, queue = {base}, deque([base])
    while queue:
        p = queue.popleft()
        for q, n in near[p]:
            if q not in seen:
                seen.add(q)
                queue.append(q)
                value[abs(n)] = []
    def expand(word):
        out = []
        for a in word:
            n = abs(a)
            if n in value:
                inner = expand(value[n])
                value[n] = inner
                out += inner if a > 0 else [-b for b in reversed(inner)]
            else:
                out.append(a)
        return free_reduce(out)
    corner = lambda face: machine.ends(face)
    squares = []
    for cell in machine.cells[2]:
        faces = [f for _, f in machine.boundary(cell)]
        steps = [corner(f) for f in faces]
        start = steps[0][0]
        if start not in seen:
            continue
        path, here, left = [], start, list(steps)
        while left:
            for k, (a, b) in enumerate(left):
                if here in (a, b):
                    there = b if here == a else a
                    path.append(number[here, there])
                    here = there
                    left.pop(k)
                    break
        squares.append(path)
    limit = 2
    while True:
        changed, rest = False, []
        for path in squares:
            word = expand(path)
            while len(word) > 1 and word[0] == -word[-1]:
                word = word[1:-1]
            if not word:
                continue
            single = [k for k, a in enumerate(word) if sum(abs(b) == abs(a) for b in word) == 1]
            if single and len(word) <= limit:
                k = single[0]
                tail = word[k + 1:] + word[:k]
                inverse = [-b for b in reversed(tail)]
                value[abs(word[k])] = inverse if word[k] > 0 else tail
                changed = True
                limit = 2
            else:
                rest.append(word)
        squares = rest
        if not changed:
            if limit > 40:
                break
            limit += 1
    used = sorted({abs(a) for w in squares for a in w} |
                  {n for n in range(1, len(machine.cells[1]) + 1)
                   if n not in value and machine.ends(machine.cells[1][n - 1])[0] in seen})
    rename = {n: k for k, n in enumerate(used, 1)}
    name = lambda w: [rename[abs(a)] * (1 if a > 0 else -1) for a in w]
    relators = sorted({tuple(name(w)) for w in squares}, key=lambda w: (len(w), w))
    def read(walk):
        return name(expand([number[p, q] for p, q in zip(walk, walk[1:])]))
    return len(used), [list(w) for w in relators], read


def coset_table(generators, relators, limit=4000):
    """Todd-Coxeter over the trivial subgroup. Returns the table of a finite group, or None."""
    signs = [s for g in range(1, generators + 1) for s in (g, -g)]
    table, parent = [dict()], [0]

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def merge(a, b):
        stack = [(a, b)]
        while stack:
            a, b = (find(c) for c in stack.pop())
            if a == b:
                continue
            a, b = min(a, b), max(a, b)
            parent[b] = a
            for s, c in table[b].items():
                c = find(c)
                if s in table[a]:
                    stack.append((table[a][s], c))
                else:
                    table[a][s] = c
                back = table[c].get(-s)
                if back is None:
                    table[c][-s] = a
                else:
                    stack.append((back, a))

    def step(a, s, make):
        a = find(a)
        if s in table[a]:
            return find(table[a][s])
        if not make:
            return None
        table.append({-s: a})
        parent.append(len(table) - 1)
        table[a][s] = len(table) - 1
        return len(table) - 1

    k = 0
    while k < len(table):
        if len(table) > limit * 20:
            return None
        if find(k) == k:
            for w in relators:
                if find(k) != k:
                    break
                c = k
                for s in w:
                    c = step(c, s, True)
                merge(c, k)
            if find(k) == k:
                for s in signs:
                    step(k, s, True)
        k += 1
    live = [k for k in range(len(table)) if find(k) == k]
    if len(live) > limit:
        return None
    place = {k: n for n, k in enumerate(live)}
    return [{s: place[find(c)] for s, c in table[k].items()} for k in live]


def smith_torsion(relators, generators):
    """First homology of a presentation: rank and torsion coefficients."""
    rows = [[sum((a > 0) - (a < 0) for a in w if abs(a) == g) for g in range(1, generators + 1)]
            for w in relators]
    diagonal = []
    while True:
        entries = [(abs(v), i, j) for i, r in enumerate(rows) for j, v in enumerate(r) if v]
        if not entries:
            break
        _, i, j = min(entries)
        clean = True
        for k, r in enumerate(rows):
            if k != i and r[j]:
                q = r[j] // rows[i][j]
                rows[k] = [a - q * b for a, b in zip(r, rows[i])]
                clean &= rows[k][j] == 0
        for c in range(generators):
            if c != j and rows[i][c]:
                q = rows[i][c] // rows[i][j]
                for r in rows:
                    r[c] -= q * r[j]
                clean &= rows[i][c] == 0
        if not clean:
            continue
        d = abs(rows[i][j])
        bad = next((k for k, r in enumerate(rows) if k != i and any(v % d for v in r)), None)
        if bad is not None:
            rows[i] = [a + b for a, b in zip(rows[i], rows[bad])]
            continue
        diagonal.append(d)
        rows.pop(i)
        for r in rows:
            r[j] = 0
    return generators - len(diagonal), [d for d in diagonal if d > 1]


def lap(plan, room_start):
    """Grid walk once around the room point (counterclockwise), starting left above it."""
    x, y = room_start
    ring = [(-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1), (1, 0), (1, 1), (0, 1), (-1, 1)]
    return [(x + a, y + b) for a, b in ring]


def generator_walk(plan, generators, i):
    """Closed walk of X for generator i on a compiled plan, from the corner left above all rows."""
    top, y = 4 * (generators - 1) + 5, 4 * (generators - i) + 2
    down = [(2, v) for v in range(top, y, -1)]
    return down + lap(plan, (4, y))[:-1] + down[::-1][0:0] + [(3, y + 1)] + down[::-1]


# ------------------------------------------------------------------ solid parts

RAILS = ((0, 0, 1), (1, 0, 1), (-1, 0, 1))
REACH = 10


def intervals(plan, bar):
    """For each grid point the stations that bar may use in the version with three bars."""
    needs = three_bars().needs[bar]
    board = set(product(range(plan.width), range(plan.height)))
    rule = {"hall": board - plan.rooms}
    for a in ARMS:
        rule["on", a] = set().union(*(o for o, _ in plan.pages[a]))
        rule["in", a] = set().union(*(r for _, r in plan.pages[a]))
    return {x: [k for k in sorted(needs) if all(x in rule[n] for n in needs[k])] for x in board}


def solid_places(plan, alpha):
    """Seven places of contact. Each is (part, part, pieces, pieces) with parts named plate, 0, 1, 2.

    A piece is a parallelepiped (center, three half edges), given in the home pose of its part."""
    half, places = alpha / 2, []

    def column(slope, xi, eta, low, high):
        middle, length = (low + high) / 2, (high - low) / 2
        return ((xi + slope * middle, eta, middle),
                ((half, 0, 0), (0, half, 0), (slope * length, 0, length)))

    wide = (REACH + plan.width + plan.height) * 2
    sheet = lambda z: ((0, 0, z), ((wide, 0, 0), (0, wide, 0), (0, 0, half)))
    for bar, side in ((0, 1), (0, -1), (1, -1), (2, 1)):
        slope, stations = RAILS[bar][0], sorted(three_bars().needs[bar])
        relief = []
        for (i, j), free in intervals(plan, bar).items():
            if side < 0 and free[0] > stations[0]:
                relief.append(column(slope, -i, -j, -REACH, free[0] - 1 + alpha))
            if side > 0 and free[-1] < stations[-1]:
                relief.append(column(slope, -i, -j, free[-1] + 1 - alpha, REACH))
        pin = column(slope, 0, 0, 0, REACH) if side < 0 else column(slope, 0, 0, -REACH, 0)
        places.append(("plate", bar, relief + [sheet(side * (REACH + half))],
                       [pin, sheet(-side * (REACH + half))]))
    for (b, c), allowed in three_bars().pairs.items():
        e, f = RAILS[b], RAILS[c]
        sides = (tuple(half * v for v in e), tuple(half * v for v in f))
        pegs = [(tuple(k * v - l * w for v, w in zip(e, f)), sides + ((0, 1, 0),))
                for k in three_bars().needs[b] for l in three_bars().needs[c] if (k, l) not in allowed]
        panel = lambda y: ((0, y, 0), ((wide, 0, 0), (0, half, 0), (0, 0, wide)))
        pegs = [((x, y + half, z), g) for (x, y, z), g in pegs]
        places.append((b, c, [((0, -half, 0), sides + ((0, 1, 0),)), panel(-1 - 2 * half)],
                       pegs + [panel(1 + 2 * half)]))
    return places


def overlap(piece, other, move):
    """Do the interiors meet when the second piece is shifted by move? Exact for parallelepipeds."""
    gap = [b + m - a for a, b, m in zip(piece[0], other[0], move)]
    edges = piece[1] + other[1]
    for g, h in combinations(edges, 2):
        n = (g[1] * h[2] - g[2] * h[1], g[2] * h[0] - g[0] * h[2], g[0] * h[1] - g[1] * h[0])
        if any(n) and abs(sum(a * b for a, b in zip(n, gap))) >= sum(
                abs(sum(a * b for a, b in zip(n, e))) for e in edges):
            return False
    return True


def collides(places, pose):
    """pose = (x, y, s, t, u). Does some pair of solids overlap?"""
    shift = {"plate": (pose[0], pose[1], 0)}
    for b in range(3):
        shift[b] = tuple(pose[2 + b] * v for v in RAILS[b])
    return any(overlap(p, q, tuple(w - v for v, w in zip(shift[a], shift[b])))
               for a, b, ours, theirs in places for p in ours for q in theirs)


EXAMPLES = {
    "sphere": (0, [[]]),
    "circle": (1, []),
    "projective plane": (1, [[1, 1]]),
    "dunce hat": (1, [[1, 1, -1]]),
    "torus": (2, [[1, 2, -1, -2]]),
    "Klein bottle": (2, [[1, 2, 1, -2]]),
    "group of order six": (2, [[1, 1], [2, 2], [1, 2, 1, 2, 1, 2]]),
}


def drawing(plan):
    """Board and pages as text. A hash is a room, o a point of an outline, a dot a free point."""
    lines = ["home"]
    for y in reversed(range(plan.height)):
        lines.append(" ".join("#" if (x, y) in plan.rooms else "." for x in range(plan.width)))
    for a in ARMS:
        for outline, area in plan.pages[a]:
            lines.append(f"page {a + 1}")
            for y in reversed(range(plan.height)):
                lines.append(" ".join("o" if (x, y) in outline else
                                      "." if (x, y) in area else " " for x in range(plan.width)).rstrip())
    return "\n".join(lines)


if __name__ == "__main__":
    print(drawing(three_rooms()))
    for key, make in CONTROLLERS.items():
        m = Machine(three_rooms(), make())
        g, r, _ = fundamental_group(m, ((0, 0), m.controller.home))
        print(f"three rooms, {m.controller.name}: {len(m.poses)} poses, Euler {m.euler()}, group {g} {r}")
    for name, (g, words) in EXAMPLES.items():
        plan = compile_words(g, words)
        check_plan(plan)
        m = Machine(plan, Star())
        gens, rels, _ = fundamental_group(m, ((0, 0), m.controller.home))
        print(f"{name}: board {plan.width} by {plan.height}, {len(plan.rooms)} rooms, "
              f"{sum(map(len, plan.pages))} outlines, {len(m.poses)} poses, Euler {m.euler()}, "
              f"homology {smith_torsion(rels, gens)}, group {gens} {rels}")
