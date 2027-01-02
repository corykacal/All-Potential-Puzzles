"""Flat trays for puzzles with two-place pieces, checked by moving real tiles.

A puzzle is given by rules, each a set of letters (piece, place): at every
moment every rule has a piece in one of its named places. `tray` lays out a
tray with loose flat tiles in one layer that is the same puzzle, and `check`
tests that by exhaustive search: it slides single tiles one cell at a time,
with an overlap test on the actual cells, and compares the result with the
puzzle. Nothing in the search uses the argument of the written proof.

The note is research/universal/flat_puzzles.md.

    py -3 -B lab/flat_puzzles.py            # all rules on two pieces, samples on three
    py -3 -B lab/flat_puzzles.py draw       # one tray as text
"""
from collections import deque
from itertools import product
import random
import sys

STEPS = ((1, 0), (-1, 0), (0, 1), (0, -1))


def sharp(rules):
    """Drop rules that name one piece in both places. They always hold."""
    return [r for r in rules if not any((i, not v) in r for i, v in r)]


def legal(n, rules):
    return [x for x in product((False, True), repeat=n)
            if all(any(x[i] == v for i, v in r) for r in rules)]


def table_rules(n, positions):
    """One rule for each forbidden position: some piece is elsewhere."""
    allowed = set(positions)
    return [frozenset((i, not x[i]) for i in range(n))
            for x in product((False, True), repeat=n) if x not in allowed]


class Tray:
    """Tiles as sets of cells at their drawn places, and the free floor."""

    def __init__(self, tiles, floor, shown, ranges):
        self.names = list(tiles)
        self.cells = [tuple(sorted(tiles[t])) for t in self.names]
        self.floor = frozenset(floor)
        self.shown = [self.names.index(t) for t in shown]
        self.ranges = [ranges[t] for t in self.names]

    def at(self, t, place):
        dx, dy = place
        return [(x + dx, y + dy) for x, y in self.cells[t]]

    def table(self, state):
        """Which tile covers which cell, or None if two meet or one leaves the floor."""
        used = {}
        for t, place in enumerate(state):
            for c in self.at(t, place):
                if c in used or c not in self.floor:
                    return None
                used[c] = t
        return used

    def moves(self, state):
        """Every slide of one tile by one cell."""
        used = self.table(state)
        for t, (dx, dy) in enumerate(state):
            for ax, ay in STEPS:
                place = (dx + ax, dy + ay)
                if all(c in self.floor and used.get(c, t) == t for c in self.at(t, place)):
                    yield t, state[:t] + (place,) + state[t + 1:]

    def homes(self):
        """Every arrangement with each tile in its own range. True overlap tests."""
        found = []
        used = {}

        def place(t, state):
            if t == len(self.names):
                found.append(tuple(state))
                return
            for spot in self.ranges[t]:
                cells = self.at(t, spot)
                if all(c in self.floor and c not in used for c in cells):
                    for c in cells:
                        used[c] = t
                    place(t + 1, state + [spot])
                    for c in cells:
                        del used[c]
        place(0, [])
        return found

    def read(self, state):
        return tuple(state[t][0] == 1 for t in self.shown)


def tray(n, rules, last=True, pin=True, bump=True, notch=True):
    """The uniform tray: pieces are rows, rules are columns.

    Without `last` the top row of push bars is left out and the wall comes down.
    `pin`, `bump` and `notch` leave out one feature, to see that it is needed.
    """
    rules = sharp([frozenset(r) for r in rules])
    m = len(rules)
    tiles, ranges, floor = {}, {}, set()

    def add(name, cells, spots):
        tiles[name] = set(cells)
        ranges[name] = spots
        for dx, dy in spots:
            floor.update((x + dx, y + dy) for x, y in tiles[name])

    for k in range(n):
        left, right, top, low = -3 * k - 3, 3 * m + 3 * k + 3, 7 * k + 2, -2 * k - 2
        frame = [(x, top) for x in range(left, 0)]
        frame += [(left, y) for y in range(low, top + 1)]
        frame += [(x, low) for x in range(left, right + 1)]
        frame += [(right, y) for y in range(low, top + 1)]
        frame += [(x, top) for x in range(3 * m + 1, right + 1)]
        add(("frame", k), frame, [(0, 0), (1, 0)])
    for k in range(n):
        for r in range(m):
            square = {(3 * r + a, 7 * k + b) for a in range(3) for b in range(3)}
            if notch and (k, True) in rules[r]:
                square.discard((3 * r, 7 * k))
            if notch and (k, False) in rules[r]:
                square.discard((3 * r + 2, 7 * k))
            add(("cross", k, r), square, [(p, q) for p in range(3) for q in range(2)])
            if k == n - 1 and not last:
                continue
            bar = {(3 * r + 2, 7 * k + b) for b in range(3, 7)}
            if bump:
                bar.add((3 * r + 3, 7 * k + 4))
            add(("push", k, r), bar, [(0, 0), (0, 1)])
    if pin:
        floor -= {(3 * r + 2, 0) for r in range(m)}
    floor = {(x, y) for x, y in floor if y < (7 * n if last else 7 * n - 4)}
    return Tray(tiles, floor, [("frame", k) for k in range(n)], ranges)


def groups(states, edges):
    """Number the groups of states joined by edges."""
    group = {}
    for s in states:
        if s in group:
            continue
        group[s] = s
        queue = deque([s])
        while queue:
            for t in edges[queue.popleft()]:
                if t not in group:
                    group[t] = s
                    queue.append(t)
    return group


def check(box, positions):
    """Compare a tray with a puzzle. Returns a list of faults, empty if none.

    The tray is the same puzzle when no slide leaves the home arrangements,
    their readings are the legal positions, hidden slides join any two with the
    same reading, and a visible slide joins two readings exactly when they are
    legal and differ in one piece. Then plays agree for every number of visible moves.
    """
    faults = []
    homes = box.homes()
    known = set(homes)
    positions = set(positions)
    shown = set(box.shown)
    quiet = {s: [] for s in homes}
    loud = set()
    for s in homes:
        for t, new in box.moves(s):
            if new not in known:
                faults.append(("leaves home", box.names[t]))
            elif t in shown:
                loud.add((box.read(s), box.read(new)))
            else:
                quiet[s].append(new)
                if box.read(s) != box.read(new):
                    faults.append(("hidden slide changes the reading", box.names[t]))
    if {box.read(s) for s in homes} != positions:
        faults.append(("readings", sorted({box.read(s) for s in homes} ^ positions)))
    group = groups(homes, quiet)
    if len(set(group.values())) != len({box.read(s) for s in homes}):
        faults.append(("hidden tiles get stuck", len(set(group.values()))))
    wanted = {(x, x[:i] + (not x[i],) + x[i + 1:]) for x in positions for i in range(len(x))}
    wanted = {(x, y) for x, y in wanted if y in positions}
    if loud != wanted:
        faults.append(("visible moves", len(loud ^ wanted)))
    return faults, len(homes)


def draw(box, state):
    """The tray as text: walls #, floor ., one letter for each tile."""
    used = box.table(state)
    xs = [x for x, _ in box.floor]
    ys = [y for _, y in box.floor]
    marks = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"
    lines = []
    for y in range(max(ys) + 1, min(ys) - 2, -1):
        lines.append("".join(
            marks[used[x, y] % len(marks)] if (x, y) in used else
            "." if (x, y) in box.floor else "#" for x in range(min(xs) - 1, max(xs) + 2)))
    return "\n".join(lines)


def all_pairs():
    """Every set of legal positions of two pieces, built from its table."""
    places = list(product((False, True), repeat=2))
    for bits in range(16):
        yield [x for j, x in enumerate(places) if bits >> j & 1]


def main():
    if sys.argv[1:] == ["draw"]:
        rules = [{(0, True), (1, True)}, {(0, False), (1, False)}]
        box = tray(2, rules)
        print(draw(box, box.homes()[0]))
        return
    for positions in all_pairs():
        rules = table_rules(2, positions)
        faults, size = check(tray(2, rules), positions)
        print("two pieces", len(positions), "legal", len(rules), "rules", size, "arrangements", faults or "same")
    rng = random.Random(1)
    letters = [(i, v) for i in range(3) for v in (False, True)]
    for _ in range(12):
        rules = [frozenset(rng.sample(letters, rng.randint(1, 3))) for _ in range(rng.randint(1, 3))]
        faults, size = check(tray(3, rules), legal(3, rules))
        print("three pieces", len(sharp(rules)), "rules", size, "arrangements", faults or "same")


if __name__ == "__main__":
    main()
