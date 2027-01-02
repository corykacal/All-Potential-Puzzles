"""The sample for raw_types.py: small instances of real puzzles from many physical families.

Each function builds one puzzle from its rules as played by hand. What counts as one
move is a choice and is stated in the note. Known shortest solutions are given where
published or well known, and the program refuses a puzzle that misses its number.
"""

from functools import lru_cache
from itertools import combinations, permutations, product
from raw_types import Puzzle

NESW = {"N": (0, -1), "E": (1, 0), "S": (0, 1), "W": (-1, 0)}


# ---- Mazes ----------------------------------------------------------------

def maze(name, rows, known=None, note="one step to the next cell"):
    """# wall, S start, G goal. Arrows ^>v< let the traveller leave only that way."""
    cell = {(x, y): c for y, r in enumerate(rows) for x, c in enumerate(r) if c not in "# "}
    start = next(p for p, c in cell.items() if c == "S")
    arrow = dict(zip("^>v<", "NESW"))

    def moves(p):
        for d, (dx, dy) in NESW.items():
            q = p[0] + dx, p[1] + dy
            if q in cell and arrow.get(cell[p], d) == d:
                yield d, "traveller", q
    return Puzzle(name, "maze", start, {p for p, c in cell.items() if c == "G"}, moves,
                  lambda p: int(cell[p] != "G"), known=known, note=note)


def corridor(n):
    return maze(f"Straight corridor of {n} rooms", ["S" + "." * (n - 2) + "G"], n - 1)


def key_maze():
    rows = ["S..#k", ".#...", ".#.##", "..D.G", "#.###"]
    cell = {(x, y): c for y, r in enumerate(rows) for x, c in enumerate(r) if c != "#"}

    def moves(s):
        p, has = s
        for d, (dx, dy) in NESW.items():
            q = p[0] + dx, p[1] + dy
            if q in cell and (cell[q] != "D" or has):
                yield d, "traveller", (q, has or cell[q] == "k")
    return Puzzle("Maze with a key and a door", "maze", ((0, 0), False), lambda s: cell[s[0]] == "G", moves,
                  note="stepping on the key picks it up for good")


def number_maze(name, grid, known=None):
    n = len(grid)

    def moves(p):
        k = grid[p[1]][p[0]]
        for d, (dx, dy) in NESW.items():
            q = p[0] + k * dx, p[1] + k * dy
            if k and 0 <= q[0] < n and 0 <= q[1] < n:
                yield d, "traveller", q
    return Puzzle(name, "maze", (0, 0), {(n - 1, n - 1)}, moves, lambda p: int(p != (n - 1, n - 1)), known=known,
                  note="jump exactly the number of cells printed underfoot")


def arrow_maze():
    grid = ["E S W S", "S E N W", "E N S W", "N E N *"]
    grid = [r.split() for r in grid]

    def moves(p):
        x, y = p
        if grid[y][x] == "*":
            return
        dx, dy = NESW[grid[y][x]]
        x, y = x + dx, y + dy
        while 0 <= x < 4 and 0 <= y < 4:
            yield (x, y), "traveller", (x, y)
            x, y = x + dx, y + dy
    return Puzzle("Arrow maze 4 by 4", "maze", (0, 0), {(3, 3)}, moves, lambda p: int(p != (3, 3)),
                  note="go any distance along the arrow underfoot")


def no_left_turn(rows):
    cell = {(x, y): c for y, r in enumerate(rows) for x, c in enumerate(r) if c != "#"}
    order = "NESW"

    def moves(s):
        p, h = s
        for turn, k in (("straight", 0), ("right", 1)):
            d = order[(order.index(h) + k) % 4]
            q = p[0] + NESW[d][0], p[1] + NESW[d][1]
            if q in cell:
                yield turn, "traveller", (q, d)
    return Puzzle("Maze without left turns", "maze", ((0, 4), "N"), lambda s: cell[s[0]] == "G", moves,
                  note="go straight on or turn right, never left and never back")


def theseus(rows):
    cell = {(x, y): c for y, r in enumerate(rows) for x, c in enumerate(r) if c != "#"}

    def chase(t, m):
        for _ in range(2):
            dx, dy = t[0] - m[0], t[1] - m[1]
            for step in ((dx > 0) - (dx < 0), 0), (0, (dy > 0) - (dy < 0)):
                q = m[0] + step[0], m[1] + step[1]
                if step != (0, 0) and q in cell:
                    m = q
                    break
        return m

    def moves(s):
        t, m = s
        if t == m or cell[t] == "G":
            return
        for d, (dx, dy) in {**NESW, "wait": (0, 0)}.items():
            q = t[0] + dx, t[1] + dy
            if q in cell and q != m:
                yield d, "Theseus", (q, m if cell[q] == "G" else chase(q, m))
    return Puzzle("Theseus and the Minotaur", "maze", ((0, 2), (4, 2)), lambda s: s[0] == (4, 4) and s[1] != s[0],
                  moves, note="the Minotaur answers each step with two steps of his own")


def twin_maze(name, one, two, known=None):
    """Two travellers obey the same command. Each stays put if a wall is in the way."""
    rooms = [{(x, y): c for y, r in enumerate(b) for x, c in enumerate(r) if c != "#"} for b in (one, two)]

    def step(room, p, d):
        q = p[0] + NESW[d][0], p[1] + NESW[d][1]
        return q if q in room else p
    start = tuple(next(p for p, c in r.items() if c == "S") for r in rooms)
    goal = tuple(next(p for p, c in r.items() if c == "G") for r in rooms)

    def moves(s):
        for d in NESW:
            yield d, d, tuple(step(r, p, d) for r, p in zip(rooms, s))
    return Puzzle(name, "maze", start, {goal}, moves, lambda s: sum(a != b for a, b in zip(s, goal)),
                  known=known, buttons="always", note="one command moves both travellers")


# ---- Ring and disc counters -----------------------------------------------

def rings(n, start=None, known=None, tail=""):
    """Ring 1 is free. Ring k+1 goes on or off when ring k is on and all before it are off."""
    def moves(s):
        yield 0, 0, (1 - s[0],) + s[1:]
        if 1 in s[:-1]:
            k = s.index(1) + 1
            yield k, k, s[:k] + (1 - s[k],) + s[k + 1:]
    return Puzzle(f"Chinese rings {n}{tail}", "sequence", start or (1,) * n, {(0,) * n}, moves, sum, buttons=True,
                  known=known or 2 ** (n + 1) // 3, note="one ring on or off is one move")


def spinout(n):
    """Spinners on a sliding rod. A spinner turns in the one round notch. The rod can go
    in until the first upright spinner is just past the notch."""
    def moves(s):
        first = next((i for i, x in enumerate(s) if x), n)
        for stop in {0, first + 1} if first < n else {0}:
            if stop < n:
                yield stop, stop, s[:stop] + (1 - s[stop],) + s[stop + 1:]
    return Puzzle(f"SpinOut with {n} spinners", "sequence", (1,) * n, {(0,) * n}, moves, sum, buttons=True,
                  known=2 ** (n + 1) // 3, note="one quarter turn is one move, pushing the rod is free")


def counter(name, base, n, note):
    """Reflected counting in any base: a digit moves only when all faster ones have
    finished their sweep. Sweeps turn round each time a slower digit has moved."""
    def moves(s):
        for sign, label in ((1, "on"), (-1, "back")):
            for i in range(n):
                up = sum(s[i + 1:]) % 2 == 0
                d = sign if up else -sign
                if 0 <= s[i] + d < base:
                    yield (i, label), i, s[:i] + (s[i] + d,) + s[i + 1:]
                    break
    last = ()
    for _ in range(n):
        last = ((base - 1) * (sum(last) % 2 == 0),) + last
    return Puzzle(name, "sequence", (0,) * n, {last}, moves, lambda s: sum(a != b for a, b in zip(s, last)),
                  known=base ** n - 1, note=note)


# ---- Stacks ---------------------------------------------------------------

def hanoi(n, pegs=3, rule="free", start=None, known=None):
    """Disc 0 is the smallest. rule: free, linear (next peg only) or cyclic (one way round)."""
    def moves(s):
        top = {}
        for d in range(n - 1, -1, -1):
            top[s[d]] = d
        for a, d in top.items():
            for b in range(pegs):
                if b == a or top.get(b, n) < d or rule == "linear" and abs(a - b) != 1 \
                        or rule == "cyclic" and b != (a + 1) % pegs:
                    continue
                yield (d, a, b), d, s[:d] + (b,) + s[d + 1:]
    title = {"free": "Hanoi", "linear": "Hanoi with moves to the next peg only,",
             "cyclic": "Hanoi with moves one way round,"}[rule]
    return Puzzle(f"{title} {n} discs on {pegs} pegs" + (" from a mixed start" if start else ""), "stack",
                  start or (0,) * n, {(pegs - 1,) * n}, moves, lambda s: sum(x != pegs - 1 for x in s),
                  known=known, note="one disc is one move")


def monsters():
    """Three monsters hold three globes. Only the biggest globe a monster holds may be passed on,
    and not to a monster that holds a bigger one."""
    def moves(s):
        for g, m in enumerate(s):
            if any(s[h] == m for h in range(g + 1, 3)):
                continue
            for to in range(3):
                if to != m and not any(s[h] == to for h in range(g + 1, 3)):
                    yield (g, m, to), g, s[:g] + (to,) + s[g + 1:]
    return Puzzle("Monsters passing three globes", "stack", (0, 0, 0), {(2, 2, 2)}, moves,
                  lambda s: sum(x != 2 for x in s), known=7, note="the published twin of Hanoi")


def panex(n, known):
    """Two stacks of n tiles hang in the outer of three slots joined at the top. No tile
    goes deeper than where it started. Swap the stacks."""
    start = tuple((side * 2, k) for side in (0, 1) for k in range(1, n + 1))
    goal = tuple((2 - side * 2, k) for side in (0, 1) for k in range(1, n + 1))

    def moves(s):
        full = set(s)
        for i, p in enumerate(s):
            deep = i % n + 1
            seen, queue = {p}, [p]
            for x, y in queue:
                near = [(x, y + 1), (x, y - 1)] + ([(x - 1, 0), (x + 1, 0)] if y == 0 else [])
                for q in near:
                    if 0 <= q[0] < 3 and 0 <= q[1] <= deep and q not in full and q not in seen:
                        seen.add(q)
                        queue.append(q)
                        yield (i, q), i, s[:i] + (q,) + s[i + 1:]
    return Puzzle(f"Panex with {n} levels", "stack", start, {goal}, moves,
                  lambda s: sum(a != b for a, b in zip(s, goal)), known=known,
                  note="one tile any distance along free track is one move")


# ---- Buttons --------------------------------------------------------------

def lights(name, near, start=None, known=None, colours=2, lit_only=False, family="buttons", note=None):
    """near[i] lists the lamps that button i changes."""
    n = len(near)
    start = start or (1,) * n

    def moves(s):
        for b, lamps in enumerate(near):
            if lit_only and not s[b]:
                continue
            t = list(s)
            for i in lamps:
                t[i] = (t[i] + 1) % colours
            yield b, b, tuple(t)
    return Puzzle(name, family, start, {(0,) * len(start)}, moves, lambda s: sum(x > 0 for x in s),
                  buttons=True if lit_only else "always", known=known, note=note or "one press is one move")


def plus(w, h, wrap=False):
    near = []
    for y in range(h):
        for x in range(w):
            row = {(x, y)}
            for dx, dy in NESW.values():
                a, b = x + dx, y + dy
                if wrap:
                    row.add((a % w, b % h))
                elif 0 <= a < w and 0 <= b < h:
                    row.add((a, b))
            near.append(sorted(a + w * b for a, b in row))
    return near


def dial_lock(name, sizes, start, steps=None, known=None, one_way=False, note=None):
    """steps[i] is the change of all dials made by one click of knob i."""
    k = len(sizes)
    steps = steps or [[int(i == j) for j in range(k)] for i in range(k)]

    def moves(s):
        for i, v in enumerate(steps):
            for sign in (1,) if one_way else (1, -1):
                yield (i, sign), i, tuple((a + sign * b) % m for a, b, m in zip(s, v, sizes))
    return Puzzle(name, "dials", start, {(0,) * k}, moves, lambda s: sum(x > 0 for x in s), buttons="always",
                  known=known, note=note or "one click of one dial is one move")


# ---- Sliders --------------------------------------------------------------

def gap_slider(name, near, start, goal, known=None, note="one tile into the gap is one move"):
    """Tiles on the places of a graph with one gap, written 0. Equal tiles may repeat."""
    def moves(s):
        g = s.index(0)
        for p in near[g]:
            t = list(s)
            t[g], t[p] = t[p], 0
            yield (s[p], p, g), s[p], tuple(t)
    return Puzzle(name, "slider", start, {goal}, moves,
                  lambda s: sum(a != b and b != 0 or a != b and a != 0 for a, b in zip(s, goal)), known=known, note=note)


def grid_near(w, h):
    return [[(x + dx) + w * (y + dy) for dx, dy in NESW.values() if 0 <= x + dx < w and 0 <= y + dy < h]
            for y in range(h) for x in range(w)]


def rush(name, text, known=None, far=True, note=None):
    """Cars on a six by six board, read row by row. X or else A leaves on the
    right. A small x is a fixed post."""
    n = 6
    cars, posts = {}, {i for i, c in enumerate(text) if c == "x"}
    for i, c in enumerate(text):
        if c not in ".ox":
            cars.setdefault(c, []).append(i)
    ids = sorted(cars)
    step = [cars[c][1] - cars[c][0] for c in ids]
    size = [len(cars[c]) for c in ids]
    lead = "A" if "X" not in ids else "X"
    k = ids.index(lead)

    def moves(s):
        full = posts | {p + step[i] * j for i, p in enumerate(s) for j in range(size[i])}
        for i, p in enumerate(s):
            d, length = step[i], size[i]
            for sign in (1, -1):
                at = p
                while True:
                    edge = at + d * (length if sign > 0 else -1)
                    if edge < 0 or edge >= n * n or edge in full or d == 1 and edge // n != at // n:
                        break
                    at += sign * d
                    yield (i, sign, abs(at - p)), i, s[:i] + (at,) + s[i + 1:]
                    if not far:
                        break
    return Puzzle(name, "slider", tuple(cars[c][0] for c in ids), lambda s: s[k] % n == n - 2, moves,
                  lambda s: int(s[k] % n != n - 2), known=known,
                  note=note or "one car any distance is one move")


def bars(name, side, rows, start, known=None):
    """The same kind of board from the website's own data, one grid step per move."""
    cells = [""] * 36
    text = ["."] * 36
    for i, ((axis, lane, length), t) in enumerate(zip(rows, start)):
        for j in range(length):
            text[lane * side + t + j if axis == "x" else (t + j) * side + lane] = "ABCDEFGHIJKLM"[i]
    return rush(name, "".join(text), known, far=False, note="website puzzle, one grid step is one move")


def blocks(name, rows, goal_piece, goal_at, known=None, far=True, limit=200000):
    """Rectangular blocks. Blocks of one shape count as equal. Letters name blocks."""
    h, w = len(rows), len(rows[0])
    cells = {}
    for y, r in enumerate(rows):
        for x, c in enumerate(r):
            if c != ".":
                cells.setdefault(c, []).append((x, y))
    corner = {c: min(v) for c, v in cells.items()}
    shape = {c: (max(x for x, _ in v) - corner[c][0] + 1, max(y for _, y in v) - corner[c][1] + 1)
             for c, v in cells.items()}
    start = tuple(sorted((shape[c], corner[c]) for c in cells))
    want = shape[goal_piece], goal_at

    def moves(s):
        full = {(x + i, y + j) for (a, b), (x, y) in s for i in range(a) for j in range(b)}
        for k, ((a, b), at) in enumerate(s):
            own = {(at[0] + i, at[1] + j) for i in range(a) for j in range(b)}
            seen, queue = {at}, [at]
            for x, y in queue:
                for dx, dy in NESW.values():
                    q = x + dx, y + dy
                    if q in seen or not (0 <= q[0] <= w - a and 0 <= q[1] <= h - b):
                        continue
                    if any((q[0] + i, q[1] + j) in full and (q[0] + i, q[1] + j) not in own
                           for i in range(a) for j in range(b)):
                        continue
                    seen.add(q)
                    if far:
                        queue.append(q)
                    piece = (a, b), at
                    yield (piece, q), piece, tuple(sorted(s[:k] + (((a, b), q),) + s[k + 1:])), ((a, b), q)
    return Puzzle(name, "slider", start, lambda s: want in s, moves, known=known, limit=limit,
                  note="one block any way through free space is one move" if far else "one grid step is one move")


# ---- Pushing, jumping, tilting --------------------------------------------

def sokoban(name, rows, known=None):
    wall = {(x, y) for y, r in enumerate(rows) for x, c in enumerate(r) if c == "#"}
    spots = {(x, y) for y, r in enumerate(rows) for x, c in enumerate(r) if c in ".*+"}
    boxes = frozenset((x, y) for y, r in enumerate(rows) for x, c in enumerate(r) if c in "$*")
    man = next((x, y) for y, r in enumerate(rows) for x, c in enumerate(r) if c in "@+")

    def moves(s):
        p, b = s
        for d, (dx, dy) in NESW.items():
            q, r = (p[0] + dx, p[1] + dy), (p[0] + 2 * dx, p[1] + 2 * dy)
            if q in wall:
                continue
            if q not in b:
                yield d, "keeper", (q, b)
            elif r not in wall and r not in b:
                yield d, q, (q, b - {q} | {r}), r
    return Puzzle(name, "pushing", (man, boxes), lambda s: s[1] == spots, moves, lambda s: len(s[1] - spots),
                  known=known, note="one step of the keeper is one move")


def pegs(name, lines, start, goal=None, known=None):
    """A peg jumps over a neighbour into a hole and the neighbour comes off."""
    def moves(s):
        for a, b, c in lines:
            if s >> a & 1 and s >> b & 1 and not s >> c & 1:
                yield (a, c), ("peg", a), s & ~(1 << a) & ~(1 << b) | 1 << c, ("peg", c)
    return Puzzle(name, "jumping", start, goal or (lambda s: s & (s - 1) == 0), moves, known=known,
                  note="one jump is one move")


def triangle_lines(n=5):
    number = {(r, c): r * (r + 1) // 2 + c for r in range(n) for c in range(r + 1)}
    return [(number[r, c], number[r + a, c + b], number[r + 2 * a, c + 2 * b]) for r, c in number
            for a, b in ((0, 1), (0, -1), (1, 0), (-1, 0), (1, 1), (-1, -1)) if (r + 2 * a, c + 2 * b) in number]


def square_lines(cells):
    number = {p: i for i, p in enumerate(sorted(cells))}
    return [(number[x, y], number[x + dx, y + dy], number[x + 2 * dx, y + 2 * dy]) for x, y in number
            for dx, dy in NESW.values() if (x + dx, y + dy) in number and (x + 2 * dx, y + 2 * dy) in number]


def frogs(a, b, back=False):
    start, goal = (1,) * a + (0,) + (2,) * b, (2,) * b + (0,) + (1,) * a

    def moves(s):
        g = s.index(0)
        for k in (1, 2):
            for p, ok in ((g - k, 1), (g + k, 2)):
                if 0 <= p < len(s) and (s[p] == ok or back and s[p]) and (k == 1 or s[(p + g) // 2] not in (s[p], 0)):
                    t = list(s)
                    t[g], t[p] = s[p], 0
                    yield (p, g), ("frog", p), tuple(t), ("frog", g)
    return Puzzle(f"Frogs and toads {a} and {b}" + (" with moves back" if back else ""), "jumping", start, {goal},
                  moves, lambda s: sum(x != y for x, y in zip(s, goal)), known=a * b + a + b,
                  note="one step or jump is one move" + ("" if back else ", never backward"))


def tilt(name, rows, starts, goals, known=None):
    """Tilt the tray. Every ball runs to the next wall or to a ball that has stopped."""
    wall = {(x, y) for y, r in enumerate(rows) for x, c in enumerate(r) if c == "#"}
    w, h = len(rows[0]), len(rows)

    def moves(s):
        for d, (dx, dy) in NESW.items():
            full, t = set(), {}
            for p in sorted(s, key=lambda p: -(p[0] * dx + p[1] * dy)):
                q = p
                while True:
                    r = q[0] + dx, q[1] + dy
                    if not (0 <= r[0] < w and 0 <= r[1] < h) or r in wall or r in full:
                        break
                    q = r
                full.add(q)
                t[p] = q
            yield d, d, tuple(t[p] for p in s)
    goals = tuple(goals)
    return Puzzle(name, "tilting", tuple(starts), {goals}, moves, lambda s: sum(a != b for a, b in zip(s, goals)),
                  buttons="always", known=known, note="one tilt is one move")


def tilt_lanes(name, rooms, start, goal, known=None):
    """Website puzzle: four pucks in four separate rooms obey the same tilts."""
    step = {"U": -5, "D": 5, "L": -1, "R": 1}

    def run(room, p, d):
        while True:
            x, y = p % 5, p // 5
            q = {"U": (x, y - 1), "D": (x, y + 1), "L": (x - 1, y), "R": (x + 1, y)}[d]
            if not (0 <= q[0] < 5 and 0 <= q[1] < 5) or room[q[1]][q[0]] == "#":
                return p
            p += step[d]
    goal = tuple(goal)

    def moves(s):
        for d in step:
            yield d, d, tuple(run(r, p, d) for r, p in zip(rooms, s))
    return Puzzle(name, "tilting", tuple(start), {goal}, moves, lambda s: sum(a != b for a, b in zip(s, goal)),
                  buttons="always", known=known, note="website puzzle, one tilt is one move")


# ---- Crossings and pouring ------------------------------------------------

def crossing(name, people, fits, safe, known=None, note="one crossing is one move"):
    """People and boat on two banks. fits(crew) says who may row. safe(bank) says who may stay."""
    everyone = frozenset(people)
    crews = [frozenset(c) for k in range(1, 4) for c in combinations(people, k) if fits(c)]

    def moves(s):
        left, boat = s
        here = left if boat else everyone - left
        for crew in crews:
            if crew <= here:
                to = (left - crew if boat else left | crew), not boat
                if safe(to[0]) and safe(everyone - to[0]):
                    yield tuple(sorted(map(str, crew))), tuple(sorted(map(str, crew))), to
    return Puzzle(name, "crossing", (everyone, True), {(frozenset(), False)}, moves, lambda s: len(s[0]) + s[1]
                  if s != (frozenset(), False) else 0, known=known, note=note)


def wolf():
    bad = ({"wolf", "goat"}, {"goat", "cabbage"})
    return crossing("Wolf, goat and cabbage", ("man", "wolf", "goat", "cabbage"),
                    lambda c: "man" in c and len(c) <= 2,
                    lambda bank: "man" in bank or not any(b <= bank for b in bad), 7)


def missionaries(n=3, seats=2, known=11):
    def moves(s):
        m, c, left = s
        for a in range(seats + 1):
            for b in range(seats + 1 - a):
                if a + b == 0 or 0 < a < b:
                    continue
                x, y = (m - a, c - b) if left else (m + a, c + b)
                if 0 <= x <= n and 0 <= y <= n and not 0 < x < y and not 0 < n - x < n - y:
                    yield (a, b), (a, b), (x, y, not left)
    return Puzzle(f"Missionaries and cannibals {n} and {n}", "crossing", (n, n, True), {(0, 0, False)}, moves,
                  lambda s: s[0] + s[1] + s[2], known=known, note="one crossing is one move, people of a kind are equal")


def couples(n=3, known=11):
    people = [(s, i) for i in range(n) for s in "HW"]

    def fine(group):
        men = {i for s, i in group if s == "H"}
        return not men or all(i in men for s, i in group if s == "W")
    return crossing(f"{n} jealous couples", people, lambda c: len(c) <= 2 and fine(c), fine, known,
                    note="one crossing is one move, each person is different")


def soldier():
    return crossing("Two soldiers and two boys", ("soldier", "soldat", "boy", "lad"),
                    lambda c: len(c) == 1 or set(c) == {"boy", "lad"}, lambda bank: True, 9,
                    note="one crossing is one move, the boat holds two boys or one soldier")


def jugs(a, b, want, tap=True, known=None):
    """Two jugs with a tap and a drain, or the same two with a third that starts full."""
    spare = a + b

    def moves(s):
        x, y = s
        rest = spare - x - y
        fill = (a, b) if tap else (min(a, x + rest), min(b, y + rest))
        yield "tank to A", 0, (fill[0], y)
        yield "tank to B", 1, (x, fill[1])
        yield "A to tank", 2, (0, y)
        yield "B to tank", 3, (x, 0)
        t = min(x, b - y)
        yield "A to B", 4, (x - t, y + t)
        t = min(y, a - x)
        yield "B to A", 5, (x + t, y - t)
    name = f"Jugs {a} and {b} with a tap, measure {want}" if tap else f"Jugs {spare}, {b} and {a} without a tap, measure {want}"
    return Puzzle(name, "pouring", (0, 0), lambda s: s[1] == want, moves, lambda s: int(s[1] != want),
                  buttons="always", known=known, note="one pour is one move")


# ---- Reordering and twisting ----------------------------------------------

def shuffler(name, family, gens, start, known=None, goal=None, note="one turn is one move"):
    """gens: name to the list that says from which place each place is filled."""
    n = len(next(iter(gens.values())))
    goal = goal or tuple(range(n))

    def moves(s):
        for k, g in gens.items():
            yield k, k if isinstance(k, str) is False else k.rstrip("2'"), tuple(s[i] for i in g)
    return Puzzle(name, family, start, {goal}, moves, lambda s: sum(a != b for a, b in zip(s, goal)),
                  buttons="always", perms=list(gens.values()) if goal == tuple(range(n)) else None, known=known, note=note)


def far_start(make, distance):
    """Build a puzzle whose start is the first position found at the given distance
    from the goal, or the farthest one. Only for reversible puzzles."""
    home = make(None)
    seen, queue = {home.start: 0}, [home.start]
    for s in queue:
        if seen[s] == distance:
            return make(s)
        for move in home.moves(s):
            if move[2] not in seen:
                seen[move[2]] = seen[s] + 1
                queue.append(move[2])
    return make(queue[-1])


def pancakes(n, distance=99):
    gens = {f"flip {k}": tuple(reversed(range(k))) + tuple(range(k, n)) for k in range(2, n + 1)}
    return far_start(lambda s: shuffler(f"Pancakes {n}", "reorder", gens, s or tuple(range(n)),
                                        note="one flip of a top stack is one move"), distance)


def burnt(n):
    def make(start):
        goal = tuple(range(1, n + 1))

        def moves(s):
            for k in range(1, n + 1):
                yield k, k, tuple(-x for x in reversed(s[:k])) + s[k:]
        return Puzzle(f"Burnt pancakes {n}", "reorder", start or goal, {goal}, moves,
                      lambda s: sum(a != b for a, b in zip(s, goal)), buttons="always",
                      note="one flip of a top stack is one move and turns it over")
    return far_start(make, 99)


def spin(n, k, distance=99):
    gens = {"turn": tuple(range(1, n)) + (0,), "turn'": (n - 1,) + tuple(range(n - 1)),
            "flip": tuple(reversed(range(k))) + tuple(range(k, n))}
    return far_start(lambda s: shuffler(f"Top Spin with {n} discs and a turntable of {k}", "reorder", gens,
                                        s or tuple(range(n)), note="one place round or one flip is one move"), distance)


def sorting(n, swaps, name):
    gens = {}
    for a, b in swaps:
        g = list(range(n))
        g[a], g[b] = b, a
        gens[a, b] = tuple(g)
    return shuffler(name, "reorder", gens, tuple(reversed(range(n))), note="one swap is one move")


@lru_cache(None)
def cube_turns():
    """Corner stickers of a cube as vectors (place, face), and the turns as permutations."""
    spots = [(p, f) for p in product((-1, 1), repeat=3) for f in range(3)]
    number = {s: i for i, s in enumerate(spots)}
    turns = {}
    for axis, side, face in ((0, 1, "R"), (1, 1, "U"), (2, 1, "F"), (0, -1, "L"), (1, -1, "D"), (2, -1, "B")):
        a, b = [i for i in range(3) if i != axis]
        g = list(range(24))
        for p, f in spots:
            if p[axis] == side:
                q = list(p)
                q[a], q[b] = -p[b], p[a]
                g[number[tuple(q), {a: b, b: a, axis: axis}[f]]] = number[p, f]
        turns[face] = tuple(g)
    return turns


def twist(name, faces, distance, half=False, known=None):
    t = cube_turns()

    def power(g, k):
        r = tuple(range(24))
        for _ in range(k):
            r = tuple(r[i] for i in g)
        return r
    gens = {}
    for f in faces:
        for k, tail in ((2, "2"),) if half else ((1, ""), (2, "2"), (3, "'")):
            gens[f + tail] = power(t[f], k)
    return far_start(lambda s: shuffler(name, "twisting", gens, s or tuple(range(24)), known,
                                        note="one turn of a face by any angle is one move"), distance)


def floppy():
    """3 by 3 by 1: four edges that can lie upside down and four corners."""
    def make(start):
        goal = (0, 1, 2, 3), (0, 0, 0, 0)

        def moves(s):
            c, e = s
            for i in range(4):
                a, b = i, (i + 1) % 4
                t = list(c)
                t[a], t[b] = t[b], t[a]
                yield i, i, (tuple(t), e[:i] + (1 - e[i],) + e[i + 1:])
        return Puzzle("Floppy cube 3 by 3 by 1", "twisting", start or goal, {goal}, moves,
                      lambda s: sum(a != b for a, b in zip(s[0] + s[1], goal[0] + goal[1])), buttons="always",
                      known=None if start is None else 8, note="one half turn of a side is one move")
    return far_start(make, 99)


def duo():
    """Pyraminx Duo: four corners that only twist and four face pieces that change places."""
    def make(start):
        goal = (0, 1, 2, 3), (0, 0, 0, 0)

        def moves(s):
            f, c = s
            for i in range(4):
                a = [j for j in range(4) if j != i]
                if i % 2:
                    a = a[::-1]
                for k in (1, 2):
                    t = list(f)
                    for j in range(3):
                        t[a[(j + k) % 3]] = f[a[j]]
                    yield (i, k), i, (tuple(t), c[:i] + ((c[i] + k) % 3,) + c[i + 1:])
        return Puzzle("Pyraminx Duo", "twisting", start or goal, {goal}, moves,
                      lambda s: sum(a != b for a, b in zip(s[0] + s[1], goal[0] + goal[1])), buttons="always",
                      known=None if start is None else 4, note="one turn of a corner is one move")
    return far_start(make, 99)


# ---- Swapping on a board --------------------------------------------------

def tokens(name, near, start, goal, known=None, family="swapping", note="one piece to a free neighbouring place is one move"):
    """Counters on the places of a graph. Equal counters may repeat, 0 is empty."""
    def moves(s):
        for p, c in enumerate(s):
            if c:
                for q in near[p]:
                    if not s[q]:
                        t = list(s)
                        t[p], t[q] = 0, c
                        yield (p, q), ("token", p), tuple(t), ("token", q)
    return Puzzle(name, family, start, {goal}, moves, lambda s: sum(a != b and a != 0 for a, b in zip(s, goal)),
                  known=known, note=note)


def knight_near(w, h):
    return [[x + a + w * (y + b) for a, b in ((1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1))
             if 0 <= x + a < w and 0 <= y + b < h] for y in range(h) for x in range(w)]


# ---- Taking apart and packing ---------------------------------------------

def voxels(name, rows, known=None, limit=4000):
    """A flat burr. Each letter is a rigid piece that slides in the plane. Piece A stays
    put. A step moves one piece or a group by one cell. A piece that can be drawn straight
    out is out, and may be put back the same way."""
    pieces = art(*rows)
    k, far = len(pieces), len(rows) + len(rows[0])

    def clear(s, team):
        rest = {(x + s[i][0], y + s[i][1]) for i in range(k) if i not in team and s[i] for x, y in pieces[i]}
        return not any((x + s[i][0], y + s[i][1]) in rest for i in team for x, y in pieces[i])
    start = ((0, 0),) * k
    seen, queue, edges = {start}, [start], []
    for s in queue:
        inside = [i for i in range(1, k) if s[i]]
        found = []
        for i in inside:
            for dx, dy in NESW.values():
                if all(clear(s[:i] + ((s[i][0] + dx * r, s[i][1] + dy * r),) + s[i + 1:], (i,)) for r in range(1, far)):
                    found.append(((i,), s[:i] + (None,) + s[i + 1:]))
        if not found:
            for r in range(1, len(inside) + 1):
                for team in combinations(inside, r):
                    for dx, dy in NESW.values():
                        t = tuple((v[0] + dx, v[1] + dy) if i in team else v for i, v in enumerate(s))
                        if clear(t, team):
                            found.append((team, t))
        for team, t in found:
            edges.append((s, t, team))
            if t not in seen:
                if len(seen) > limit:
                    raise ValueError("too many positions")
                seen.add(t)
                queue.append(t)
    done = {s for s in seen if not any(s[1:])}
    return Puzzle.from_graph(name, start, done, edges, "assembly", two_way=True, known=known,
                             misplaced=lambda s: sum(v is not None for v in s[1:]),
                             note="one unit slide of a piece or group is one move, and so is drawing a piece out")


def art(*rows):
    """Cells of each letter in a picture."""
    found = {}
    for y, r in enumerate(rows):
        for x, c in enumerate(r):
            if c not in ". ":
                found.setdefault(c, set()).add((x, y))
    return [found[c] for c in sorted(found)]


def order_packing(name, n, needs, known=None, note="putting in or taking out one piece is one move", anyone=False):
    """Piece i goes in only after the pieces needs[i] and comes out only before them.
    anyone: one of them is enough, and a piece may leave if the rest still stands."""
    full = (1 << n) - 1
    mask = [sum(1 << j for j in needs.get(i, ())) for i in range(n)]

    def stands(s):
        if not anyone:
            return all(not s >> i & 1 or s & mask[i] == mask[i] for i in range(n))
        built, more = 0, True
        while more:
            more = False
            for i in range(n):
                if s >> i & 1 and not built >> i & 1 and (not mask[i] or built & mask[i]):
                    built |= 1 << i
                    more = True
        return built == s

    def moves(s):
        for i in range(n):
            t = s ^ 1 << i
            if stands(t):
                yield i, i, t
    return Puzzle(name, "packing", 0, {full}, moves, lambda s: n - bin(s).count("1"), known=known, buttons=True, note=note)


def placing(name, spots, clash, goal, known=None, family="packing", note="putting down or lifting one piece is one move"):
    """Put pieces on a board so that no two clash. spots: list of (piece, place)."""
    def moves(s):
        for i, a in enumerate(spots):
            if i in s:
                yield i, a[0], s - {i}
            elif not any(clash(a, spots[j]) for j in s):
                yield i, a[0], s | {i}
    return Puzzle(name, family, frozenset(), goal, moves, known=known, note=note)


def queens(n):
    spots = [(f"queen {y + 1}", (x, y)) for y in range(n) for x in range(n)]

    def clash(a, b):
        (x, y), (u, v) = a[1], b[1]
        return x == u or y == v or abs(x - u) == abs(y - v)
    return placing(f"{n} queens", spots, clash, lambda s: len(s) == n, n)


def langford(n=3):
    spots = [(k, (i, i + k + 1)) for k in range(1, n + 1) for i in range(2 * n - k - 1)]
    return placing(f"Langford pairs up to {n}", spots, lambda a, b: a[0] == b[0] or set(a[1]) & set(b[1]),
                   lambda s: len(s) == n, n)


# ---- Drawing and rolling --------------------------------------------------

def one_line(name, lines, start, known=None):
    """Draw a figure without lifting the pen and without going over a line twice."""
    full = (1 << len(lines)) - 1

    def moves(s):
        p, done = s
        for i, (a, b) in enumerate(lines):
            if not done >> i & 1 and p in (a, b):
                yield i, "pen", (b if p == a else a, done | 1 << i)
    return Puzzle(name, "drawing", (start, 0), lambda s: s[1] == full, moves,
                  lambda s: bin(full ^ s[1]).count("1"), known=known, note="one line is one move")


def tour(name, near, start, known=None, closed=False):
    """Visit every place once."""
    full = (1 << len(near)) - 1

    def moves(s):
        p, done = s
        for q in near[p]:
            if not done >> q & 1:
                yield q, "traveller", (q, done | 1 << q)
    return Puzzle(name, "drawing", (start, 1 << start),
                  lambda s: s[1] == full and (not closed or start in near[s[0]]), moves, known=known,
                  note="one step to a place not seen yet is one move")


def bloxorz(name, rows, known=None):
    """A block one by one by two tips over its edges. It must stand on the goal."""
    cell = {(x, y): c for y, r in enumerate(rows) for x, c in enumerate(r) if c in "oST"}
    start = next(p for p, c in cell.items() if c == "S")
    goal = next(p for p, c in cell.items() if c == "T")

    def moves(s):
        (x, y), (u, v) = s
        for d, (dx, dy) in NESW.items():
            if (x, y) == (u, v):
                t = sorted([(x + dx, y + dy), (x + 2 * dx, y + 2 * dy)])
            elif (u - x, v - y) == (abs(dx), abs(dy)):
                q = (u + dx, v + dy) if dx + dy > 0 else (x + dx, y + dy)
                t = [q, q]
            else:
                t = [(x + dx, y + dy), (u + dx, v + dy)]
            if all(p in cell for p in t):
                yield d, "block", tuple(t)
    return Puzzle(name, "rolling", (start, start), {(goal, goal)}, moves, lambda s: int(s != (goal, goal)),
                  known=known, note="one tip is one move")


def die(name, links, start, goal, side, known=None, note="one roll is one move"):
    """A die rolls along open links. State: cell and the numbers on its east, north and top."""
    open_ = {(a, b) for a, b in links} | {(b, a) for a, b in links}
    tip = {"N": lambda x, y, z: (x, z, 7 - y), "S": lambda x, y, z: (x, 7 - z, y),
           "E": lambda x, y, z: (z, y, 7 - x), "W": lambda x, y, z: (7 - z, y, x)}
    delta = {"N": -side, "S": side, "E": 1, "W": -1}

    def moves(s):
        at, f = s
        for d in tip:
            if (at, at + delta[d]) in open_:
                yield d, "die", (at + delta[d], tip[d](*f))
    return Puzzle(name, "rolling", start, {goal}, moves, lambda s: int(s[0] != goal[0]) + int(s[1] != goal[1]),
                  known=known, note=note)


def flexagon(n=3):
    return Puzzle("Trihexaflexagon", "folding", 0, {2}, lambda s: [("flex", "paper", (s + 1) % n), ("turn and flex", "paper", (s - 1) % n)],
                  known=1, note="one pinch flex is one move, each face in front is one position")


# ---- The library's own website puzzles ------------------------------------

def exchange(rule):
    """Six pegs, three in each bank. Change bank. See research/puzzles/exchange.md."""
    def legal(m):
        a, b = m & 7, m >> 3
        single = (a & a - 1) == 0 and (b & b - 1) == 0
        return m > 0 and (rule == "Open" or (rule == "Shell" and m != 63) or
                          rule == "Restricted" and (not a or not b or single))

    def moves(m):
        for i in range(6):
            if legal(m ^ 1 << i):
                yield i, i, m ^ 1 << i
    return Puzzle(f"Exchange, {rule} rule", "buttons", 7, {56}, moves, lambda m: bin(m ^ 56).count("1"), buttons=True,
                  known=6, note="website puzzle, one peg turned is one move")


def relay(name, cuts, known):
    edges = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (4, 5), (4, 1), (1, 2), (2, 3), (3, 4)]
    return Puzzle.from_graph(name, 1, {5}, [(*edges[i], "ring") for i in cuts], "wire", two_way=True,
                             misplaced=lambda p: int(p != 5), known=known,
                             note="website puzzle, one gate crossed is one move")


def key_bunch(name, stops, levels, keys, known):
    """Three keys in one tight ring. All teeth in the ring must suit one height."""
    big = 99
    lo = [k["lo"] + [99] for k in keys[:2]] + [keys[2]["lo"] + [-99]]
    hi = [k["hi"] + [levels - 1] for k in keys[:2]] + [keys[2]["hi"] + [99]]
    lo[1][-1], hi[1][-1] = 0, -big
    lo[0][-1] = big

    def moves(s):
        for i in range(3):
            rest = [j for j in range(3) if j != i]
            low = max(lo[j][s[j]] for j in rest)
            top = min(hi[j][s[j]] for j in rest)
            for d in (1, -1):
                y = s[i]
                while True:
                    z = y + d
                    if not 0 <= z <= stops or max(low, lo[i][y], lo[i][z]) > min(top, hi[i][y], hi[i][z]):
                        break
                    y = z
                    yield (i, y - s[i]), i, s[:i] + (y,) + s[i + 1:]
    return Puzzle(name, "wire", (0, 0, 0), lambda s: s[2] == stops, moves, lambda s: int(s[2] != stops), known=known,
                  note="website puzzle, one key any distance is one move")


def necklace(name, shift, crossing_, active, start, goal, known):
    """Twelve dials join track ends. The track must stay one single loop."""
    cols, rows, count = 4, 3, 12
    line = [0] * 48

    def join(a, b):
        line[a], line[b] = b, a
    for i in range(count):
        if i % cols < cols - 1:
            join(4 * i + 1, 4 * i + 7)
        if i < count - cols:
            join(4 * i + 2, 4 * (i + cols))
    rim = [0, 4, 8, 12, 13, 29, 45, 46, 42, 38, 34, 35, 19, 3]
    for j in range(shift, len(rim), 2):
        join(rim[j], rim[(j + 1) % len(rim)])

    def whole(state):
        p, seen = 0, 0
        while True:
            bit = 1 << (p >> 2)
            p = line[p ^ (2 if bit & crossing_ else 3 if bit & state else 1)]
            seen += 1
            if p == 0:
                return seen == 24

    def moves(s):
        for i in range(count):
            if active >> i & 1 and whole(s ^ 1 << i):
                yield i, i, s ^ 1 << i
    return Puzzle(name, "buttons", start, {goal}, moves, lambda s: bin(s ^ goal).count("1"), buttons=True,
                  known=known, note="website puzzle One Necklace, one dial turned is one move")


def climbers(name, levels, known=None):
    """Pegs in zigzag grooves of one disc each. All change height together, by one step."""
    words = []
    for ls in levels:
        w = [ls[0]]
        for to in ls[1:]:
            while w[-1] != to:
                w.append(w[-1] + (1 if to > w[-1] else -1))
        words.append(w)
    last = tuple(len(w) - 1 for w in words)

    def moves(s):
        for sign in (1, -1):
            ways = [[p + d for d in (1, -1) if 0 <= p + d < len(w) and w[p + d] == w[p] + sign]
                    for p, w in zip(s, words)]
            for t in product(*ways):
                yield (sign, tuple(b - a for a, b in zip(s, t))), "axle", t
    return Puzzle(name, "dials", (0,) * len(words), {last}, moves, lambda s: sum(a != b for a, b in zip(s, last)),
                  known=known, note="website puzzle Dials, one step of the common height is one move")


def ferry(name, packing, letters, goal, known):
    """Six pieces slide in a five by five tray until the named berth is free."""
    full = (1 << 25) - 1
    left = sum(1 << 5 * y for y in range(5))

    def moves(s):
        taken = 0
        for m in s:
            taken |= m
        for i, m in enumerate(s):
            rest = taken ^ m
            for d, t in (("right", None if m & left << 4 else m << 1), ("left", None if m & left else m >> 1),
                         ("down", m << 5 if m << 5 <= full else None), ("up", None if m & 31 else m >> 5)):
                if t is not None and not t & rest:
                    yield (i, d), letters[i], s[:i] + (t,) + s[i + 1:]
    return Puzzle(name, "slider", tuple(packing), lambda s: not any(m & goal for m in s), moves, known=known,
                  note="website puzzle, one grid step of one piece is one move")


def quilt(name, goal, known):
    """Three rows and three columns of notched tiles. A sweep turns one or two lines over."""
    shifts = []
    for axis in "RC":
        for i in range(3):
            for span in (1, 2):
                if i + span <= 3:
                    shifts.append((axis, ((1 << span) - 1) << i))

    def moves(s):
        for axis, m in shifts:
            if axis == "R":
                yield (axis, m), (axis, m), s ^ m << 9
            else:
                flip = m << 12
                for j in range(3):
                    if s >> 9 + j & 1:
                        flip |= m << 3 * j
                yield (axis, m), (axis, m), s ^ flip
    return Puzzle(name, "buttons", 0, {goal}, moves, lambda s: bin(s ^ goal).count("1"), buttons="always",
                  known=known, note="website puzzle, one sweep is one move")


def breakwater(name, n, start, goal, known):
    """Dominoes around one hole. Turn two that lie side by side, but never next to an open exit."""
    k = (n - 1) // 2
    strips = []
    for side in range(4):
        for offset in (-2, -1):
            strip = []
            for y in range(k):
                for x in (k + offset, k + offset + 2):
                    row = y if side < 2 else n - 1 - y
                    strip.append((x * n + row, "V") if side % 2 else (row * n + x, "H"))
            strips.append(strip)

    def exits(b):
        return sum({1 << (i >> 1) for i, strip in enumerate(strips) if all(b[j] == c for j, c in strip)})

    def moves(b):
        now = exits(b)
        if not now:
            return
        for y in range(1, n):
            for x in range(1, n):
                edge = (y == 1) | (x == 1) << 1 | (y == n - 1) << 2 | (x == n - 1) << 3
                if edge & now:
                    continue
                j = (y - 1) * n + x - 1
                pair = b[j:j + 2] + b[j + n:j + n + 2]
                new = {"HhHh": "VVvv", "VVvv": "HhHh"}.get(pair)
                if new:
                    t = b[:j] + new[:2] + b[j + 2:j + n] + new[2:] + b[j + n + 2:]
                    if exits(t):
                        yield (x, y), (x, y), t
    return Puzzle(name, "buttons", start, {goal}, moves, lambda s: sum(a != b for a, b in zip(s, goal)), known=known,
                  buttons=True, note="website puzzle, one pair of dominoes turned is one move")


def stopper(name, text, known=None):
    """Blocks of cubes go through a ragged hole into a room of three by three by three."""
    cells, hole = {}, set()
    for i, c in enumerate(text):
        p = i % 3, i // 3 % 3, i // 9
        if c != ".":
            cells.setdefault(c, set()).add(p)
            if p[2] == 3:
                hole.add(p[:2])
    shapes = [sorted(cells[c]) for c in sorted(cells)]

    def place(i, v):
        """Cells of block i moved by v, or None if it hits a wall or the lid."""
        found = set()
        for x, y, z in shapes[i]:
            q = x + v[0], y + v[1], z + v[2]
            if q[2] < 0 or q[2] < 3 and not (0 <= q[0] < 3 and 0 <= q[1] < 3) or q[2] == 3 and q[:2] not in hole:
                return None
            found.add(q)
        return found
    above = []
    for s in shapes:
        low = min(z for _, _, z in s)
        above.append(4 - low)

    def moves(s):
        for i, v in enumerate(s):
            full = set().union(*[place(j, w) for j, w in enumerate(s) if j != i and w != "out"])
            if v == "out":
                # Lower the block from any spot above the lid, straight down one cell or more.
                for dx in range(-3, 4):
                    for dy in range(-3, 4):
                        for dz in range(above[i] - 1, -9, -1):
                            q = place(i, (dx, dy, dz))
                            if q is None or q & full:
                                break
                            yield (i, dx, dy, dz), i, s[:i] + ((dx, dy, dz),) + s[i + 1:]
                continue
            for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
                w = v
                while True:
                    w = w[0] + d[0], w[1] + d[1], w[2] + d[2]
                    if w[2] >= above[i]:
                        yield (i, "out"), i, s[:i] + ("out",) + s[i + 1:]
                        break
                    q = place(i, w)
                    if q is None or q & full:
                        break
                    yield (i, d, w), i, s[:i] + (w,) + s[i + 1:]
    start = ("out",) * len(shapes)
    return Puzzle(name, "packing", start, {((0, 0, 0),) * len(shapes)}, moves,
                  lambda s: sum(v != (0, 0, 0) for v in s), known=known,
                  note="website puzzle, one block any distance one way is one move")


# ---- The sample -----------------------------------------------------------

def sample():
    """All puzzles of the census in a fixed order."""
    out = []
    add = out.append
    add(corridor(6))
    add(corridor(11))
    add(maze("Hedge maze without islands", ["S#.....", ".###.#.", ".#...#.", ".#.###.", ".#...#.", ".###.#.", ".....#G"], 28))
    add(maze("Hedge maze with islands", ["S......", ".#.##.#", ".#....#", "...#.#.", ".#.#...", ".#...#.", "...#..G"]))
    add(maze("Maze of one-way streets", ["S>.v.", "^#v#v", ".<.>.", "v#^#v", ".>.>G"]))
    add(key_maze())
    add(number_maze("Number maze 5 by 5", [[3, 2, 2, 1, 2], [1, 3, 1, 3, 1], [2, 1, 2, 1, 3], [3, 3, 1, 2, 2], [1, 2, 3, 1, 0]]))
    add(arrow_maze())
    add(no_left_turn(["#.#.G", ".....", ".#..#", ".#...", ".#..."]))
    add(theseus([".....", "#.#..", "..##.", ".#...", "....G"]))
    add(twin_maze("Twin maze", [".#..", "#...", "G#..", "..S."], ["#...", "###.", "S.#.", "G..."]))
    for n in (3, 4, 6):
        add(rings(n))
    add(rings(3, (0, 0, 1), 7, " with only the last ring on"))
    for n in (4, 6):
        add(spinout(n))
    add(counter("Binary disc lock with 4 discs", 2, 4, "every disc turns only when all faster ones have finished"))
    add(counter("Kugellager with 2 balls", 5, 2, "counted in ball moves, slides of the carrier are free"))
    add(counter("Ternary sweep lock with 3 bolts", 3, 3, "a bolt moves only when all faster ones are at the end of their sweep"))
    add(hanoi(3, known=7))
    add(hanoi(4, known=15))
    add(hanoi(4, start=(0, 1, 2, 0)))
    add(hanoi(3, rule="linear", known=26))
    add(hanoi(3, rule="cyclic"))
    add(hanoi(3, 4, known=5))
    add(hanoi(4, 4, known=9))
    add(monsters())
    add(panex(1, 3))
    add(panex(2, 13))
    add(panex(3, 42))
    add(lights("Lights Out 2 by 2", plus(2, 2), known=4))
    add(lights("Lights Out 3 by 3", plus(3, 3), known=5))
    add(lights("Lights Out 3 by 3, middle lamp only", plus(3, 3), (0, 0, 0, 0, 1, 0, 0, 0, 0), 5))
    add(lights("Lights Out 4 by 4", plus(4, 4), known=4))
    add(lights("Lights Out on a ring of 6", [[(i - 1) % 6, i, (i + 1) % 6] for i in range(6)], known=2))
    add(lights("Lights Out on a ring of 5", [[(i - 1) % 5, i, (i + 1) % 5] for i in range(5)], known=5))
    add(lights("Lights Out 2 by 2 with three colours", plus(2, 2), (0, 0, 1, 2), colours=3))
    add(lights("Lights Out 3 by 3, lit buttons only", plus(3, 3), lit_only=True, note="only a lit lamp may be pressed"))
    add(lights("Merlin 3 by 3", [[0, 1, 3, 4], [0, 1, 2], [1, 2, 4, 5], [0, 3, 6], [1, 3, 4, 5, 7], [2, 5, 8],
                                 [3, 4, 6, 7], [6, 7, 8], [4, 5, 7, 8]], known=None))
    add(lights("Six light switches", [[i] for i in range(6)], known=6))
    add(dial_lock("Lock with 3 dials of 4 digits", (4, 4, 4), (2, 2, 2), known=6))
    add(dial_lock("Coupled lock, each knob turns the next dial too", (4, 4, 4), (2, 0, 0), [[1, 1, 0], [0, 1, 1], [0, 0, 1]], known=6,
                  note="one click of one knob is one move"))
    add(dial_lock("Lock with 3 dials of 5 digits", (5, 5, 5), (2, 2, 2), known=6))
    add(dial_lock("Lock with dials that turn one way only", (4, 4), (1, 1), one_way=True, known=6))
    add(climbers("Dials with 2 discs", [[0, 3, 1, 5], [0, 4, 2, 5]]))
    add(climbers("Dials with 3 discs", [[0, 4, 1, 4, 1, 4, 3, 5], [0, 3, 2, 3, 2, 3, 2, 5], [0, 3, 1, 4, 1, 3, 1, 5]]))
    add(far_start(lambda s: gap_slider("3-puzzle 2 by 2", grid_near(2, 2), s or (1, 2, 3, 0), (1, 2, 3, 0), 6 if s else None), 99))
    add(far_start(lambda s: gap_slider("5-puzzle 2 by 3", grid_near(3, 2), s or (1, 2, 3, 4, 5, 0), (1, 2, 3, 4, 5, 0),
                                       21 if s else None), 99))
    add(gap_slider("Two-colour slider 2 by 3", grid_near(3, 2), (1, 1, 1, 2, 2, 0), (2, 2, 1, 1, 1, 0)))
    add(gap_slider("8-puzzle", grid_near(3, 3), (8, 6, 7, 2, 5, 4, 3, 0, 1), (1, 2, 3, 4, 5, 6, 7, 8, 0), 31))
    add(far_start(lambda s: gap_slider("Wilson's seven-place slider", [[1, 5, 6], [0, 2], [1, 3], [2, 4, 6], [3, 5], [4, 0], [0, 3]],
                                       s or (0, 1, 2, 3, 4, 5, 6), (0, 1, 2, 3, 4, 5, 6)), 99))
    add(rush("Rush Hour card 1", "AA...OP..Q.OPXXQ.OP..Q..B...CCB.RRR.", 8))
    add(rush("Rush Hour hardest card", "IBBxooIooLDDJAALooJoKEEMFFKooMGGHHHM", None))
    add(bars("Website sliding bars, level 1", 6, [("x", 2, 2), ("y", 3, 2), ("y", 0, 3), ("x", 0, 3), ("x", 3, 3), ("y", 4, 3),
                                                  ("y", 1, 2), ("y", 2, 2), ("x", 5, 2), ("y", 5, 2), ("y", 5, 2)],
             [1, 1, 0, 2, 0, 3, 0, 4, 0, 0, 4], 5))
    add(blocks("Klotski", ["BAAC", "BAAC", "DEEF", "DGHF", "I..J"], "A", (1, 3), 81))
    add(blocks("Big square past three small ones, 3 by 3", ["AA.", "AAb", "cd."], "A", (1, 1)))
    add(blocks("Two bars and a square, 4 by 4", ["AABC", "AABC", "DDEF", "...G"], "A", (0, 2), 15))
    add(ferry("Website Ferry, level 2", [4325376, 33824, 3211264, 16920, 25952256, 71], "DABLOT", 7536640, 6))
    add(sokoban("Sokoban Microban 1", ["####", "# .#", "#  ###", "#*@  #", "#  $ #", "#  ###", "####"], 33))
    add(sokoban("Sokoban Microban 2", ["######", "#    #", "# #@ #", "# $* #", "# .* #", "#    #", "######"]))
    add(sokoban("Sokoban with one box", ["#######", "#  @  #", "# $ # #", "#   . #", "#######"]))
    add(pegs("Peg solitaire on 10 holes", triangle_lines(4), (1 << 10) - 1 & ~(1 << 1), None, 8))
    add(pegs("Peg solitaire on 15 holes", triangle_lines(5), (1 << 15) - 1 & ~1, None, 13))
    english = sorted((x, y) for x in range(7) for y in range(7) if 2 <= x <= 4 or 2 <= y <= 4)
    at = {p: 1 << i for i, p in enumerate(english)}
    add(pegs("Peg solitaire, the cross on 33 holes", square_lines(english),
             sum(at[p] for p in ((3, 1), (3, 2), (3, 3), (3, 4), (2, 2), (4, 2))), {at[3, 3]}, 5))
    add(frogs(2, 2))
    add(frogs(3, 3))
    add(frogs(2, 2, True))
    add(tilt("Tilt maze with one ball", ["......", "#.....", ".....#", ".#.#.#", "....#.", "..#..."], [(0, 0)], [(5, 4)], 12))
    add(tilt("Tilt maze with two balls", ["...#.", ".....", ".#.#.", "..#..", "....#"], [(0, 4), (4, 2)], [(4, 3), (1, 4)], 21))
    add(tilt_lanes("Website Tilt, level 1", [[".###.", "..##.", "#.#..", "#.#.#", "#...#"], ["####.", "##...", "...##", ".###.", "....."],
                                             [".#...", "...#.", "####.", "#..#.", "##..."], ["#.#.#", "..#..", ".###.", ".#...", "...##"]],
                   [6, 24, 7, 22], [5, 12, 5, 6], 4))
    add(tilt_lanes("Website Tilt, level 2", [["#....", "####.", "...#.", ".#...", ".####"], [".....", ".###.", "##...", "#..##", "#####"],
                                             [".....", ".###.", "###..", "..#.#", "#...#"], ["###..", "#...#", "..###", ".###.", "....."]],
                   [17, 14, 14, 24], [1, 5, 5, 11], 8))
    add(wolf())
    add(missionaries())
    add(missionaries(2, 2, 5))
    add(couples())
    add(couples(2, 5))
    add(soldier())
    add(jugs(3, 5, 4, True, 6))
    add(jugs(3, 5, 4, False, 6))
    add(jugs(4, 9, 6, True, 8))
    for n in (3, 4, 5):
        add(pancakes(n))
    add(burnt(3))
    add(spin(5, 3))
    add(spin(6, 4))
    add(sorting(3, [(0, 1), (1, 2)], "Sorting 3 books by swapping neighbours"))
    add(sorting(4, [(0, 1), (1, 2), (2, 3)], "Sorting 4 books by swapping neighbours"))
    add(sorting(4, list(combinations(range(4), 2)), "Sorting 4 books by swapping any two"))
    add(twist("Cube 2 by 2 by 1", "RF", 99, True))
    add(twist("Cube 2 by 2 by 2 with half turns only", "RUF", 99, True))
    add(twist("Cube 2 by 2 by 2 with two faces", "RU", 9))
    add(floppy())
    add(duo())
    ring8 = [[(i - 1) % 8, (i + 1) % 8] for i in range(8)]
    add(tokens("Four knights change places, 3 by 3", knight_near(3, 3), (1, 0, 1, 0, 0, 0, 2, 0, 2), (2, 0, 2, 0, 0, 0, 1, 0, 1), 16,
               note="one knight move is one move, knights of one colour are equal"))
    add(tokens("Four trains on a ring of 8 stations", ring8, (1, 0, 1, 0, 2, 0, 2, 0),
               (2, 0, 2, 0, 1, 0, 1, 0), 16, "swapping"))
    add(tokens("Six knights change places, 3 by 4", knight_near(3, 4), (1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 2), (2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1), 16,
               note="one knight move is one move, knights of one colour are equal"))
    add(tokens("Three engines on a T of track", [[1], [0, 2], [1, 3, 5], [2, 4], [3], [2, 6], [5]], (1, 2, 0, 0, 0, 0, 0), (2, 1, 0, 0, 0, 0, 0),
               None, "swapping"))
    add(voxels("Pin in a bent channel", ["AAAAA", "A...A", "ABA.A", "AAA.A"], 4))
    add(voxels("Bar held by a bolt", ["AAAAAA", "AA.AAA", "AACAAA", "ABCBBB", "ABBBBB", "AAAAAA"], 5))
    add(order_packing("Suitcase packed in any order, 4 things", 4, {}, 4))
    add(order_packing("Suitcase packed in any order, 6 things", 6, {}, 6))
    add(order_packing("Nested bowls, 5 deep", 5, {i: (i - 1,) for i in range(1, 5)}, 5))
    add(order_packing("Brick pyramid of 6", 6, {3: (0, 1), 4: (1, 2), 5: (3, 4)}, 6, "laying or lifting one brick is one move"))
    add(order_packing("Jigsaw strip of 6, each piece next to one already there", 6,
                      {0: (1,), 1: (0, 2), 3: (2, 4), 4: (3, 5), 5: (4,)}, 6, anyone=True))
    add(stopper("Website Stopper, level 1", "BB.BA.AAABBBAABAAABBB..CAAA...CCCCCC", 4))
    add(queens(4))
    add(queens(5))
    add(langford())
    house = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]
    add(one_line("House of Santa Claus in one line", house, 0, 8))
    add(one_line("Five-pointed star with its rim in one line", list(combinations(range(5), 2)), 0, 10))
    cube = [[i ^ 1, i ^ 2, i ^ 4] for i in range(8)]
    add(tour("Round trip on a cube", cube, 0, 7, True))
    add(tour("Knight's tour 3 by 4", knight_near(3, 4), 0, 11))
    add(bloxorz("Bloxorz level 1", ["ooo       ", "oSoooo    ", "ooooooooo ", " ooooooooo", "     ooToo", "      ooo "], 7))
    add(die("Die on an open board 3 by 3", [(a, b) for a in range(9) for b in grid_near(3, 3)[a] if a < b], (0, (3, 5, 1)), (0, (3, 2, 6)), 3))
    links = [[0, 1], [0, 5], [1, 2], [2, 7], [5, 10], [6, 7], [6, 11], [8, 9], [8, 13], [9, 14], [10, 11], [11, 12], [12, 13], [13, 14],
             [13, 18], [14, 19], [18, 23], [19, 24], [23, 24]]
    add(die("Website Roll, level 1", links, (10, (3, 5, 1)), (14, (4, 5, 6)), 5, 8, "website puzzle, one roll is one move"))
    add(flexagon())
    for rule in ("Open", "Shell", "Restricted"):
        add(exchange(rule))
    add(relay("Website Relay, level 1", [0, 1, 2, 7, 8], 2))
    add(relay("Website Relay, level 2", [0, 1, 2, 3, 5], 3))
    add(key_bunch("Website Key Bunch, level 1", 7, 4, [{"lo": [1, 2, 1, 0, 0, 0, 2], "hi": [2, 2, 2, 1, 0, 2, 3]},
                                                       {"lo": [1, 0, 1, 0, 0, 0, 0], "hi": [3, 1, 3, 1, 3, 2, 3]},
                                                       {"lo": [0, 0, 1, 3, 0, 0, 0], "hi": [1, 1, 3, 3, 3, 1, 2]}], 10))
    add(necklace("Website One Necklace, level 1", 1, 512, 2166, 2078, 2072, 4))
    add(necklace("Website One Necklace, level 2", 1, 512, 2290, 88, 2072, 6))
    add(quilt("Website Quilt, level 1", 4, 4))
    add(breakwater("Website Breakwater, level 2", 7, "VVVVVVVvvvvvvvVVVHhHhvvv.VVVVVVVvvvvvvvHhVHhHhHhv",
                   "VHhHhHhvHhHhVVVHhHhvvvHh.HhVHhHhHhvVVHhHhVvvHhHhv", 9))
    return out
