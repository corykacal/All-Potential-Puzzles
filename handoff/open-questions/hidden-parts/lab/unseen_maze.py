"""A ball in a closed maze that nobody can see, moved by tilts.

Checks for research/tilt/unseen_maze.md. Plain Python, no packages.

    python -B lab/unseen_maze.py            quick checks, about a minute
    python -B lab/unseen_maze.py --table    shortest lists for small grids
    python -B lab/unseen_maze.py --toys     the recommended sealed mazes

A maze is a dictionary: cell -> set of letters whose passage is open. Cells are (x, y) or (x, y, z).
Letters R L D U (F B in the third direction). One step moves the ball one cell or not at all. Full roll
moves it until the next passage is closed.
"""
import itertools
import random
import sys

WAY = {"R": (1, 0, 0), "L": (-1, 0, 0), "D": (0, 1, 0), "U": (0, -1, 0), "F": (0, 0, 1), "B": (0, 0, -1)}
BACK = {"R": "L", "L": "R", "D": "U", "U": "D", "F": "B", "B": "F"}


def shift(c, a):
    return tuple(p + q for p, q in zip(c, WAY[a]))


def maze(cells, passages):
    """Cells and a list of pairs (cell, letter)."""
    m = {c: set() for c in cells}
    for c, a in passages:
        d = shift(c, a)
        m[c].add(a)
        m[d].add(BACK[a])
    return m


def picture(text):
    """Rows of cells with '-' between them, and rows of '|' below them. '#' is solid, '^' in a cell
    means that the cell is also open to the next level. Levels are separated by an empty line."""
    cells, passages, exit_ = [], [], None
    for z, level in enumerate(text.strip("\n").split("\n\n")):
        rows = level.split("\n")
        for j, row in enumerate(rows):
            for i, ch in enumerate(row):
                if j % 2 == 0 and i % 2 == 0 and ch not in "# ":
                    c = (i // 2, j // 2)
                    cells.append(c + (z,))
                    if ch == "G":
                        exit_ = c + (z,)
                    if ch == "^":
                        passages.append((c + (z,), "F"))
                if ch == "-":
                    passages.append(((i // 2, j // 2, z), "R"))
                if ch == "|":
                    passages.append(((i // 2, j // 2, z), "D"))
    return maze(cells, passages), exit_


def step(m, c, a):
    return shift(c, a) if a in m[c] else c


def roll(m, c, a):
    k = 0
    while a in m[c]:
        c = shift(c, a)
        k += 1
    return c, k


def passes(m, start, goal, word):
    """One-step tilts. Does the ball visit the goal?"""
    c = start
    if c == goal:
        return True
    for a in word:
        c = step(m, c, a)
        if c == goal:
            return True
    return False


def reach(m, start):
    seen = {start}
    todo = [start]
    while todo:
        c = todo.pop()
        for a in m[c]:
            d = shift(c, a)
            if d not in seen:
                seen.add(d)
                todo.append(d)
    return seen


def grid(rows, cols):
    """All wall patterns of a grid with the given size."""
    cells = [(x, y, 0) for y in range(rows) for x in range(cols)]
    edges = [(c, "R") for c in cells if c[0] + 1 < cols] + [(c, "D") for c in cells if c[1] + 1 < rows]
    for k in range(1 << len(edges)):
        yield maze(cells, [e for i, e in enumerate(edges) if k >> i & 1])


# ---------------------------------------------------------------- lists for all mazes of a strip

def near_list(n):
    """2 by n, start top left, exit bottom left. Length 3n - 2."""
    return "DR" * (n - 1) + "D" + "L" * (n - 1)


def ruler(t):
    return t & -t


def far_list(n):
    """2 by n, any start, exit in the last column. Length of order n log n."""
    word = ""
    for t in range(1, 3 * n + 1):
        k = min(ruler(t), n)
        for a in "DU":
            word += "R" * (2 * k) + (a + "L") * k + a + "R" * (k + 1)
    return word


def turns(word, size, up="R", down="L"):
    """Largest v with points t0 < ... < t2v of the horizontal position, high, low, high, ...,
    neighbours at least `size` apart."""
    h, v, state, low, high = 0, 0, "high", 0, 0
    for a in word:
        h += (a == up) - (a == down)
        if state == "high":            # look for a drop from the running maximum
            high = max(high, h)
            if high - h >= size:
                state, low = "low", h
        else:
            low = min(low, h)
            if h - low >= size:
                v += 1
                state, high = "high", h
    return v


def staged(word, rows, cols, size):
    """The maze that a given word finds hardest. Blocks of two rows with a return row between them.
    Each stage has a dead end of length `size`, in the row that the word enters."""
    blocks = (rows + 1) // 3
    stages = (cols - 1) // (size + 1)
    cells = [(x, y, 0) for y in range(rows) for x in range(cols)]
    passages = []
    last = cols - 1
    for b in range(blocks):
        y = 3 * b
        tail = stages * (size + 1)
        passages += [((x, y + r, 0), "R") for r in (0, 1) for x in range(cols - 1)
                     if not (x < tail and x % (size + 1) == size)]
        passages += [((x, y, 0), "D") for x in range(0, tail + 1, size + 1)]
        if b + 1 < blocks:
            passages += [((last, y + 1, 0), "D"), ((0, y + 2, 0), "D")]
            passages += [((x, y + 2, 0), "R") for x in range(cols - 1)]
        else:
            passages += [((last, r, 0), "D") for r in range(y + 1, rows - 1)]
    m = maze(cells, passages)
    gates = {(3 * b, j * (size + 1) + size): None for b in range(blocks) for j in range(stages)}
    c = (0, 0, 0)
    for a in word:
        key = (c[1] - c[1] % 3, c[0])
        if a == "R" and c[1] % 3 < 2 and gates.get(key, 0) is None:
            good = key[0] + 1 - (c[1] - key[0])     # open the other row
            gates[key] = good
            m[(c[0], good, 0)].add("R")
            m[(c[0] + 1, good, 0)].add("L")
        c = step(m, c, a)
    for (y, x), g in gates.items():
        if g is None:
            m[(x, y, 0)].add("R")
            m[(x + 1, y, 0)].add("L")
    return m


def low_bound(rows, cols):
    """Proved lower bound for start top left, exit bottom right, rows by cols."""
    def half(r, c):
        return 2 * ((r + 1) // 3) * sum((c - 1) // (s + 1) for s in range(1, c - 1))
    return half(rows, cols) + half(cols, rows)


# ---------------------------------------------------------------- knowing where the ball is

def tables(m, full):
    """next[a][i], and the three kinds of sound."""
    cells = sorted(m)
    at = {c: i for i, c in enumerate(cells)}
    letters = "RLDU" + ("FB" if any("F" in s for s in m.values()) else "")
    nxt, far = {}, {}
    for a in letters:
        pairs = [roll(m, c, a) if full else (step(m, c, a), int(a in m[c])) for c in cells]
        nxt[a] = [at[p[0]] for p in pairs]
        far[a] = [p[1] for p in pairs]
    return cells, nxt, far


def split(bag, nxt, sound):
    parts = {}
    for i in bag:
        parts.setdefault(sound(i), set()).add(nxt[i])
    return [frozenset(p) for p in parts.values()]


def worst(m, full, hear):
    """Least number of tilts after which the place of the ball is known for certain, None if never.
    hear: 'silent', 'click' or 'distance'."""
    cells, nxt, far = tables(m, full)
    sounds = {"silent": lambda a: (lambda i: 0), "click": lambda a: (lambda i: far[a][i] > 0),
              "distance": lambda a: (lambda i: far[a][i])}[hear]
    top = frozenset(range(len(cells)))
    bags, next_bags = [top], {}
    for b in bags:
        if b in next_bags or len(b) == 1:
            continue
        next_bags[b] = [split(b, nxt[a], sounds(a)) for a in nxt]
        bags += [p for parts in next_bags[b] for p in parts]
    done = {b: 0 for b in bags if len(b) == 1}
    k = 0
    while top not in done:
        k += 1
        new = [b for b in next_bags if b not in done
               and any(all(done.get(p, k) < k for p in parts) for parts in next_bags[b])]
        if not new:
            return None
        for b in new:
            done[b] = k
    return done[top]


def surely(m, goal, starts, hear):
    """Full roll, the exit catches a ball that rests on it. Can the player win for certain?"""
    cells, nxt, far = tables(m, True)
    g = cells.index(goal)
    sounds = {"silent": lambda a: (lambda i: 0), "click": lambda a: (lambda i: far[a][i] > 0),
              "distance": lambda a: (lambda i: far[a][i])}[hear]
    top = frozenset(cells.index(s) for s in starts) - {g}
    bags, next_bags = [top], {}
    for b in bags:
        if b in next_bags or not b:
            continue
        next_bags[b] = [[p - {g} for p in split(b, nxt[a], sounds(a))] for a in nxt]
        bags += [p for parts in next_bags[b] for p in parts]
    done = {frozenset()}
    while True:
        new = {b for b in next_bags if b not in done and any(all(p in done for p in q) for q in next_bags[b])}
        if not new:
            return top in done
        done |= new


TRAP = """
o-o-o
| |
o-G #
|
o # #
"""
TRAP_STOPS = """
o-o-o
| |
o-o #
| |
o G #
"""
CLICK_SAVES = """
o G #
| |
o-o o
| | |
o o-o
    |
# # o
"""
DISTANCE_SAVES = """
o G # #
| |
o-o # o
| |   |
o o-o-o
      |
# # # o
"""
PLUS = """
# o #
  |
o-o-o
  |
# o #
"""
AITCH = """
o o
| |
o-o
| |
o o
"""
SEVEN = """
o o
| |
o-o
| |
o o
|
o #
"""


def star(d, a):
    axes = ["R", "D", "F"][:d]
    cells, passages = {(0, 0, 0)}, []
    for p in axes:
        for w in (p, BACK[p]):
            c = (0, 0, 0)
            for _ in range(a):
                passages.append((c, w))
                c = shift(c, w)
                cells.add(c)
    return maze(sorted(cells), passages)


# ---------------------------------------------------------------- several balls

def channels(lengths):
    """All tuples of places reachable in parallel straight channels after all balls were pushed left."""
    start = (0,) * len(lengths)
    seen, todo = {start}, [start]
    while todo:
        s = todo.pop()
        for t in (tuple(min(p + 1, n - 1) for p, n in zip(s, lengths)), tuple(max(p - 1, 0) for p in s)):
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return seen


def nested(lengths, s):
    return all(s[i] <= s[j] and lengths[i] - s[i] <= lengths[j] - s[j]
               for i in range(len(s)) for j in range(len(s)) if lengths[i] <= lengths[j])


# ---------------------------------------------------------------- checks

def checks():
    for n in range(2, 7):
        w, f = near_list(n), far_list(n)
        assert len(w) == 3 * n - 2
        for m in grid(2, n):
            part = reach(m, (0, 0, 0))
            if (0, 1, 0) in part:
                assert passes(m, (0, 0, 0), (0, 1, 0), w)
            if n <= 5:
                for y in (0, 1):
                    for s in reach(m, (n - 1, y, 0)):
                        assert passes(m, s, (n - 1, y, 0), f)
    print("strip lists: near exit up to 2 by 6, far exit up to 2 by 5, all mazes")
    rng = random.Random(1)
    for _ in range(4000):
        w = "".join(rng.choice("RL") * rng.choice((1, 1, 2, 3, 7)) for _ in range(rng.randrange(1, 25)))
        assert len(w) >= 2 * sum(turns(w, s) for s in range(1, len(w) + 1))
    print("turns lemma on 4000 random words")
    for rows, cols in ((2, 9), (2, 20), (5, 12), (6, 9)):
        for _ in range(60):
            w = "".join(rng.choice("RRRLDU") * rng.choice((1, 2, 5)) for _ in range(rng.randrange(10, 900)))
            for size in range(1, cols - 1):
                m = staged(w, rows, cols, size)
                assert (cols - 1, rows - 1, 0) in reach(m, (0, 0, 0))
                if passes(m, (0, 0, 0), (cols - 1, rows - 1, 0), w):
                    assert turns(w, size) >= (rows + 1) // 3 * ((cols - 1) // (size + 1))
    f = far_list(20)
    for size in range(1, 19):
        m = staged(f, 2, 20, size)
        assert passes(m, (0, 0, 0), (19, 1, 0), f)
        assert turns(f, size) >= 19 // (size + 1)
    print("hard mazes: every list that solves its own staged maze makes the promised turns")
    for text, starts, want in (
            (TRAP, [(1, 0, 0), (0, 1, 0)], (False, False, False)),
            (TRAP_STOPS, [(1, 0, 0), (1, 1, 0), (0, 1, 0)], (False, False, False)),
            (CLICK_SAVES, [(0, 1, 0), (2, 2, 0)], (False, True, True)),
            (DISTANCE_SAVES, [(1, 1, 0), (3, 2, 0)], (False, False, True))):
        m, g = picture(text)
        for s in starts:
            assert surely(m, g, [s], "silent")
        got = tuple(surely(m, g, starts, h) for h in ("silent", "click", "distance"))
        print("trap maze", len(m), "cells: silent, click, distance win:", got)
        assert got == want
    for name, text in (("plus", PLUS), ("H", AITCH), ("seven", SEVEN)):
        m, _ = picture(text)
        print(name, "full roll:", [worst(m, True, h) for h in ("silent", "click", "distance")],
              "one step:", [worst(m, False, h) for h in ("silent", "click")])
    for d, a in ((1, 1), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)):
        s, c = worst(star(d, a), False, "silent"), worst(star(d, a), False, "click")
        print("star", d, a, "silent", s, "click", c)
        assert s == (3 * d - 1) * a and c <= 2 * a + 2 * d - 1
    for k in (2, 3, 4):
        for ls in itertools.combinations_with_replacement(range(1, 7), k):
            assert channels(ls) == {s for s in itertools.product(*map(range, ls)) if nested(ls, s)}
    print("channels: reachable exactly the nested places, up to 4 channels of length 6")
    print("lower bound", [(n, low_bound(2, n)) for n in (5, 20, 100)], "far list",
          [(n, len(far_list(n))) for n in (5, 20, 100)])


if __name__ == "__main__":
    checks()
