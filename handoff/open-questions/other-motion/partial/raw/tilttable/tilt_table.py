"""Draw the map of moves first and get the maze.

Input: a tilt table. For each place it says where the ball stops after a tilt to the left, right,
up and down. Output: a flat maze with exactly this table, or the reason why there is none.
The rule is proved in proofs/TiltTables.lean. See research/motion/tilt_tables.md.

    python3 -B lab/tilt_table.py                 a small example and the twisted band
    python3 -B lab/tilt_table.py my_table.json   {"a": ["a", "b", "a", "c"], ...}
    python3 -B lab/tilt_table.py --count 4       how many tables there are

The order in each list is left, right, up, down.
"""
import json
import sys
from itertools import product

LEFT, RIGHT, UP, DOWN = range(4)
STEP = [(-1, 0), (1, 0), (0, 1), (0, -1)]
NAME = ["left", "right", "up", "down"]


class NoMaze(ValueError):
    """The table breaks one of the conditions. The text says which one."""


def arrange(items, before):
    """Number the items so that each pair (a, b) in `before` is in order, or return a circle."""
    items = sorted(set(items), key=str)
    after = {a: set() for a in items}
    for a, b in before:
        after[a].add(b)
    number, left = {}, set(items)
    while left:
        free = [a for a in items if a in left and not any(a in after[b] for b in left)]
        if not free:
            # Everything that is left has something before it. Walk back until a repeat.
            walk = [next(a for a in items if a in left)]
            while walk.count(walk[-1]) < 2:
                walk.append(next(b for b in items if b in left and walk[-1] in after[b]))
            return None, walk[walk.index(walk[-1]):][::-1]
        number[free[0]] = len(number)
        left.remove(free[0])
    return number, None


def demands(table):
    """Pairs of columns (named by upper ends) and pairs of rows (named by left ends)."""
    columns, rows = set(), set()
    for s, t in table.items():
        if t[LEFT] != s:
            columns.add((table[t[LEFT]][UP], t[UP]))
        if t[RIGHT] != s:
            columns.add((t[UP], table[t[RIGHT]][UP]))
        if t[DOWN] != s:
            rows.add((table[t[DOWN]][LEFT], t[LEFT]))
        if t[UP] != s:
            rows.add((t[LEFT], table[t[UP]][LEFT]))
    return columns, rows


def build(table):
    """Return (place, walls). `place[s]` is a cell (x, y), y grows upward. A wall (x, y, 'side')
    is right of the cell, a wall (x, y, 'top') is above it."""
    for s, t in table.items():
        if len(t) != 4 or any(q not in table for q in t):
            raise NoMaze(f"{s} needs four results that are places of the table")
    for s, t in table.items():
        for a, b in ((LEFT, RIGHT), (RIGHT, LEFT), (UP, DOWN), (DOWN, UP)):
            if table[t[b]][a] != t[a]:
                raise NoMaze(f"from {s}: {NAME[b]} and then {NAME[a]} must end like "
                             f"{NAME[a]} alone")
    seen = {}
    for s, t in table.items():
        key = t[LEFT], t[UP]
        if key in seen:
            raise NoMaze(f"{seen[key]} and {s} are in the same row and in the same column")
        seen[key] = s
    columns, rows = demands(table)
    x, circle = arrange([t[UP] for t in table.values()], columns)
    if circle:
        raise NoMaze("columns (named by upper ends) each left of the next in a circle: "
                     + ", ".join(map(str, circle)))
    y, circle = arrange([t[LEFT] for t in table.values()], rows)
    if circle:
        raise NoMaze("rows (named by left ends) each below the next in a circle: "
                     + ", ".join(map(str, circle)))
    place = {s: (x[t[UP]], y[t[LEFT]]) for s, t in table.items()}
    walls = set()
    for s, t in table.items():
        a, b = place[s]
        if t[LEFT] == s:
            walls.add((a - 1, b, "side"))
        if t[RIGHT] == s:
            walls.add((a, b, "side"))
        if t[UP] == s:
            walls.add((a, b, "top"))
        if t[DOWN] == s:
            walls.add((a, b - 1, "top"))
    return place, walls


def roll(walls, cell, d, limit=10 ** 6):
    """Roll cell by cell. This does not use the table."""
    x, y = cell
    for _ in range(limit):
        wall = [(x - 1, y, "side"), (x, y, "side"), (x, y, "top"), (x, y - 1, "top")][d]
        if wall in walls:
            return x, y
        x, y = x + STEP[d][0], y + STEP[d][1]
    raise RuntimeError("the ball never stops")


def read_table(place, walls):
    """The tilt table of the places of a maze, found by rolling."""
    name = {c: s for s, c in place.items()}
    return {s: [name[roll(walls, c, d)] for d in range(4)] for s, c in place.items()}


def draw(place, walls):
    """A picture in letters, with the outer frame added."""
    w = 1 + max(x for x, _ in place.values())
    h = 1 + max(y for _, y in place.values())
    name = {c: str(s)[:1] for s, c in place.items()}
    lines = []
    for y in range(h - 1, -2, -1):
        lines.append("+" + "".join(
            ("---" if y in (-1, h - 1) or (x, y, "top") in walls else "   ") + "+"
            for x in range(w)))
        if y >= 0:
            lines.append("|" + "".join(
                f" {name.get((x, y), ' ')} " + ("|" if x == w - 1 or (x, y, "side") in walls
                                               else " ") for x in range(w)))
    return "\n".join(lines)


def axes(n):
    """All pairs (first, second) of maps with first after second = first and the reverse."""
    def split(rest):
        if not rest:
            yield []
            return
        a, others = rest[0], rest[1:]
        for bits in product((0, 1), repeat=len(others)):
            block = [a] + [b for b, k in zip(others, bits) if k]
            for more in split([b for b, k in zip(others, bits) if not k]):
                yield [block] + more
    for blocks in split(list(range(n))):
        for ends in product(*(product(b, repeat=2) for b in blocks)):
            lo, hi = [0] * n, [0] * n
            for b, (p, q) in zip(blocks, ends):
                for s in b:
                    lo[s], hi[s] = p, q
            yield tuple(lo), tuple(hi)


def connected(table):
    """Every place can be reached from every other one."""
    for s in table:
        seen, todo = {s}, [s]
        while todo:
            for q in table[todo.pop()]:
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
        if len(seen) < len(table):
            return False
    return True


def count(n):
    """Labeled tables with n places: (laws hold, maze exists, maze and all connected)."""
    one = list(axes(n))
    good = back = 0
    for h in one:
        for v in one:
            table = {s: (h[0][s], h[1][s], v[0][s], v[1][s]) for s in range(n)}
            try:
                build(table)
            except NoMaze:
                continue
            good += 1
            back += connected(table)
    return len(one) ** 2, good, back


EXAMPLE = {"a": "abac", "b": "abbb", "c": "cdac", "d": "cdde", "e": "eede"}
TWIST = {"a": "abad", "b": "abbc", "c": "cdbc", "d": "cdad"}


def main(args):
    if args[:1] == ["--count"]:
        for n in range(1, int(args[1]) + 1):
            print(n, *count(n))
        return
    tables = [json.load(open(args[0]))] if args else [EXAMPLE, TWIST]
    for table in tables:
        try:
            place, walls = build(table)
        except NoMaze as why:
            print("No flat maze:", why)
            continue
        assert read_table(place, walls) == {s: list(t) for s, t in table.items()}
        print(draw(place, walls))


if __name__ == "__main__":
    main(sys.argv[1:])
