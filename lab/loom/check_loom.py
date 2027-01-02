# STILL MISSING: a run on the stored fish. There are none yet, so for now only the broken fish is checked.
"""Second opinion on the Loom fish, from a solver that shares nothing with the program that makes them.

    py -3 -B lab/loom/check_loom.py [fish.json, or - to read from a pipe]

A fish is a card with a maze. Its map has one line per row and one line between two rows: o is a cell, - and |
are gaps in the walls. The fish slides head first, left end first, under three floats on cross rods. The pin of
each float stands in the maze. One push moves the fish or one float any distance, as long as every pin finds a
gap at every step. At stop c the fish has come c columns far, and the float whose rod stands r columns behind
the first rod is over column c - 1 - r. A float beside the fish stays in its row. A latch behind the fish keeps
it from going back past its first stop. It is won at the last stop, where every float is off the fish.

Checked for every stored fish:
- the outline: in the head (columns 0 and 1) and the tail (column 9) only the middle row has a lane, column 8 has
  none in the outer rows, all other cells are joined, and the middle row is open from the head to column 4
- the fewest pushes from the locked start to the win
- the number of positions a player can reach, the won one included
- no trap: however the floats are moved while the fish is pushed in, it can be brought out once the latch is shut
- no two fish are the same, also not in the mirror
The broken fish below must be refused for exactly the two faults listed with it.
The measures live, dull and effort come from a simulated player and are not checked.
"""
import json, os, sys

COLUMNS, ROWS, MIDDLE, LOCK, RODS = 10, 5, 2, 5, (0, 2, 4)
# The cells of the maze
HOLLOW = {(row, x) for row in range(ROWS) for x in range(2, 9) if x < 8 or 0 < row < 4} | {(MIDDLE, x) for x in (0, 1, 9)}

# In the first row there is a room at column 4 that opens only towards the head. A float that is led into it
# while the fish goes in can never leave, because the fish would have to go back past the latch.
BROKEN = {"rods": [0, 2, 4], "lock": 5, "start": [2, 2, 2], "pushes": 19, "positions": 359, "map": [
    " o o o o-o o o-o o o ",
    "     | |   |   |     ",
    " o o o-o o o o-o-o o ",
    "       | | |   | |   ",
    "-o-o-o-o-o o-o-o o-o-",
    "         | | |   |   ",
    " o o o-o-o-o o-o-o o ",
    "     | |   |   |     ",
    " o o o-o-o o-o-o o o "]}
FAULTS = ["20 pushes, stored 19", "1 of 2 ways to shut the latch is a trap, such as floats in rows 0, 2, 2"]


class Fish:
    def __init__(self, stored):
        self.map, self.rods, self.lock = stored["map"], stored["rods"], stored["lock"]
        self.wide, self.rows = len(self.map[0]), (len(self.map) + 1) // 2
        self.last = self.wide // 2 + max(self.rods) + 1
        self.start = (self.lock, *stored["start"])

    def outline(self):
        """What is wrong with the drawing."""
        if len(self.map) != 2 * ROWS - 1 or {len(line) for line in self.map} != {2 * COLUMNS + 1}:
            return [f"the map is not a drawing of {ROWS} rows and {COLUMNS} columns"]
        for y, line in enumerate(self.map):
            for x, mark in enumerate(line):
                if mark not in ({(0, 1): " o", (0, 0): " -", (1, 1): " |", (1, 0): " "}[y % 2, x % 2]):
                    return [f"the map has {mark!r} in line {y} at place {x}"]
        bad = []
        # Every gap as the two cells it joins. Columns -1 and 10 are outside.
        gaps = [((y // 2, x // 2 - 1), (y // 2, x // 2)) for y in range(0, 2 * ROWS, 2) for x in range(0, 2 * COLUMNS + 1, 2) if self.map[y][x] == "-"]
        gaps += [((y // 2, x // 2), (y // 2 + 1, x // 2)) for y in range(1, 2 * ROWS - 1, 2) for x in range(1, 2 * COLUMNS, 2) if self.map[y][x] == "|"]
        ends = {(MIDDLE, -1), (MIDDLE, COLUMNS)}
        wrong = [g for g in gaps if not set(g) <= HOLLOW | ends]
        if wrong:
            bad.append(f"a gap where the fish is solid, between row and column {wrong[0][0]} and {wrong[0][1]}")
        seen = [(MIDDLE, -1)]
        for cell in seen:
            seen += {c for g in gaps if cell in g for c in g} - set(seen)
        if set(seen) != HOLLOW | ends:
            bad.append(f"{len((HOLLOW | ends) - set(seen))} cells are not joined to the opening in the head")
        if any(self.map[2 * MIDDLE][2 * x] != "-" for x in range(5)):
            bad.append("the middle row is not open from the head to column 4")
        if tuple(self.rods) != RODS or self.start != (LOCK, *(MIDDLE,) * len(RODS)):
            bad.append("the rods or the start are not the usual ones")
        return bad

    def step(self, at, part, way, low):
        """The position after one step of the fish, part 0, or of a float. None when something is in the way."""
        to = at[:part] + (at[part] + way,) + at[part + 1:]
        if part:
            x, y = 2 * (at[0] - 1 - self.rods[part - 1]) + 1, at[part] + to[part]
            return to if 0 < x < self.wide and 0 < y < len(self.map) and self.map[y][x] == "|" else None
        if not low <= to[0] <= self.last:
            return None
        for rod, row in zip(self.rods, at[1:]):
            x = 2 * (max(at[0], to[0]) - 1 - rod)
            if 0 <= x < self.wide and self.map[2 * row][x] != "-":
                return None
        return to

    def spread(self, sources, low, high):
        """Fewest pushes from the nearest source to every position, with the fish between two stops."""
        far, queue = dict.fromkeys(sources, 0), list(sources)
        for at in queue:
            for part in range(len(at)):
                for way in (1, -1):
                    to = self.step(at, part, way, low)
                    while to and to[0] <= high:
                        if to not in far:
                            far[to] = far[at] + 1
                            queue.append(to)
                        to = self.step(to, part, way, low)
        return far

    def traps(self):
        """Positions right after the latch has shut from which the fish never comes out.
        Before that moment and after it every step can be taken back, so two floods tell everything."""
        rows = self.start[1:]
        loaded = self.spread([(0, *rows)], 0, self.lock - 1)
        shut = {self.step(at, 0, 1, 0) for at in loaded if at[0] == self.lock - 1} - {None}
        free = self.spread([(self.last, *rows)], self.lock, self.last)
        return sorted(shut - set(free)), len(shut)


def check(stored):
    """All disagreements with one stored fish, as sentences, and my own numbers."""
    fish = Fish(stored)
    bad = fish.outline()
    if bad:
        return bad, {}
    far = fish.spread([fish.start], fish.lock, fish.last)
    mine = {"pushes": min((n for at, n in far.items() if at[0] == fish.last), default=None), "positions": len(far)}
    bad += [f"{mine[name]} {name}, stored {stored.get(name)}" for name in mine if mine[name] != stored.get(name)]
    traps, ways = fish.traps()
    if traps:
        bad.append(f"{len(traps)} of {ways} ways to shut the latch {'is a trap' if len(traps) == 1 else 'are traps'}, "
                   f"such as floats in rows {', '.join(map(str, traps[0][1:]))}")
    return bad, mine


def main(args):
    bad, _ = check(BROKEN)
    print("The broken fish is refused for its two faults" if bad == FAULTS else f"WRONG: the broken fish gives {bad}")
    wrong = bad != FAULTS
    path = args[0] if args else os.path.join(os.path.dirname(os.path.abspath(__file__)), "fish.json")
    if path != "-" and not os.path.exists(path):
        print("No fish are stored")
        return 1 if args or wrong else 0
    with (sys.stdin if path == "-" else open(path, encoding="utf-8")) as file:
        shoal = json.load(file)
    levels, seen = {}, {}
    for k, stored in enumerate(shoal, 1):
        bad, mine = check(stored)
        twin = seen.setdefault(min(tuple(stored["map"]), tuple(stored["map"][::-1])), k)
        if twin != k:
            bad.append(f"the same maze as fish {twin}")
        for fault in bad:
            print(f"DISAGREES: fish {k}, level {stored.get('level')}, seed {stored.get('seed')}: {fault}")
        wrong += bool(bad)
        levels.setdefault(stored.get("level"), []).append(mine)
    for level, all_ in sorted(levels.items()):
        ranges = (f"{min(v)} to {max(v)} {name}" for name in ("pushes", "positions") if (v := [m[name] for m in all_ if m.get(name)]))
        print(f"level {level}: {len(all_)} fish, " + ", ".join(ranges))
    print(f"{len(shoal)} fish checked, {wrong} wrong")
    return 1 if wrong or not shoal else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
