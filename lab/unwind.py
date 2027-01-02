"""Unwind plays of a machine of bars whose rules concern one or two bars at a time.

A machine is a list of sizes and a table of rules. Bar `i` stands at one of the places
0, 1, ..., sizes[i]-1. `allowed[i, j]` with i < j is the set of pairs (x, y) such that bar `i` at
`x` and bar `j` at `y` may occur together. A pair of bars that is missing from the table is free.
A step is a triple (bar, gap, up): the bar crosses the gap between `gap` and `gap + 1`, upward when
`up` is 1 and downward when it is -1. A play is a list of steps from a legal pose.

    python3 -B unwind.py            shows the worked example of the note

`unwind` follows `proofs/Unwind.lean`. `Stacks` is the quick version with one stack for every gap.
`Ranges` prepares the rules once. Then each step costs about the number of bars, up to a logarithm.
"""

from bisect import bisect_right
from itertools import product


class Machine:
    """Bars on straight tracks with rules between pairs."""

    def __init__(self, sizes, allowed=None):
        self.sizes = tuple(sizes)
        self.allowed = {pair: frozenset(ok) for pair, ok in (allowed or {}).items()}
        for i, j in self.allowed:
            if not 0 <= i < j < len(self.sizes):
                raise ValueError("rules are listed for pairs i < j")
        self._free = {}
        self.asked = 0

    def fits(self, i, x, j, y):
        """Bar i at x and bar j at y may occur together."""
        if i > j:
            i, x, j, y = j, y, i, x
        ok = self.allowed.get((i, j))
        return ok is None or (x, y) in ok

    def legal(self, pose):
        return all(0 <= x < n for x, n in zip(pose, self.sizes)) and all(
            (pose[i], pose[j]) in ok for (i, j), ok in self.allowed.items())

    def poses(self):
        return [p for p in product(*map(range, self.sizes)) if self.legal(p)]

    def gaps(self):
        return [(i, g) for i, n in enumerate(self.sizes) for g in range(n - 1)]

    def independent(self, a, b):
        """Crossing gap a and crossing gap b never disturb each other."""
        if a[0] == b[0]:
            return False
        key = (a, b) if a < b else (b, a)
        if key not in self._free:
            self.asked += 1
            (i, x), (j, y) = key
            self._free[key] = all(self.fits(i, x + s, j, y + t) for s in (0, 1) for t in (0, 1))
        return self._free[key]

    def step(self, pose, step):
        """The pose after a step, or None when the step is not possible or not legal."""
        i, g, up = step
        start, stop = (g, g + 1) if up == 1 else (g + 1, g)
        if pose[i] != start:
            return None
        q = pose[:i] + (stop,) + pose[i + 1:]
        return q if self.legal(q) else None

    def steps(self, pose):
        """All steps from a pose, with the poses they lead to."""
        out = []
        for i, x in enumerate(pose):
            for s in ((i, x, 1), (i, x - 1, -1)):
                q = self.step(pose, s)
                if q is not None:
                    out.append((s, q))
        return out

    def play(self, pose, steps):
        """The last pose of a play, or None when the play is not legal."""
        if not self.legal(pose):
            return None
        for s in steps:
            pose = self.step(pose, s)
            if pose is None:
                return None
        return pose


def reverse(step):
    return step[0], step[1], -step[2]


def backwards(play):
    return [reverse(s) for s in reversed(play)]


def push(machine, step, play):
    """Put a step in front of a play. It cancels against the first reversed step that it can reach
    through independent steps. Otherwise it stays."""
    for k, other in enumerate(play):
        if other == reverse(step):
            return play[:k] + play[k + 1:]
        if not machine.independent(step[:2], other[:2]):
            break
    return [step] + play


def unwind(machine, play):
    """The shortest play of the same kind."""
    out = []
    for step in reversed(play):
        out = push(machine, step, out)
    return out


class Stacks:
    """One stack of marks for every gap of every bar. A step puts its direction on the stack of its
    own gap and a blank mark 0 on the stack of every gap that it disturbs. If the top of its own
    stack shows the other direction, one mark is taken off each of these stacks instead."""

    def __init__(self, machine):
        gaps = machine.gaps()
        self.stack = {g: [] for g in gaps}
        self.near = {g: [h for h in gaps if h != g and not machine.independent(g, h)] for g in gaps}
        self.touched = 0

    def feed(self, step):
        gap, up = step[:2], step[2]
        own = self.stack[gap]
        self.touched += 1 + len(self.near[gap])
        if own and own[-1] == -up:
            own.pop()
            for h in self.near[gap]:
                self.stack[h].pop()
        else:
            own.append(up)
            for h in self.near[gap]:
                self.stack[h].append(0)

    def key(self):
        return tuple(tuple(self.stack[g]) for g in sorted(self.stack))

    def empty(self):
        return not any(self.stack.values())

    def read(self):
        """A shortest play that leaves these stacks. Works on a copy. A gap whose top mark is a
        direction is free to give its step as the last one of the play."""
        stack = {g: list(s) for g, s in self.stack.items()}
        ready = [g for g, s in stack.items() if s and s[-1]]
        out = []
        while ready:
            g = ready.pop()
            s = stack[g]
            while s and s[-1]:
                out.append((*g, s.pop()))
                for h in self.near[g]:
                    stack[h].pop()
                    if stack[h] and stack[h][-1]:
                        ready.append(h)
        out.reverse()
        return out


class Track:
    """The steps of one bar that are left, with their times and with the lowest and highest place of
    every final stretch. Level r holds the extremes over 2**r places in a row."""

    def __init__(self, place):
        self.time, self.step = [], []
        self.low, self.high = [[place]], [[place]]

    def push(self, time, step, place):
        self.time.append(time)
        self.step.append(step)
        for table, best in ((self.low, min), (self.high, max)):
            table[0].append(place)
            r, size = 1, len(table[0])
            while 2 ** r <= size:
                if r == len(table):
                    table.append([])
                table[r].append(best(table[r - 1][-1], table[r - 1][-1 - 2 ** (r - 1)]))
                r += 1

    def pop(self):
        self.time.pop()
        self.step.pop()
        for table in (self.low, self.high):
            size = len(table[0])
            for r, row in enumerate(table):
                if 2 ** r <= size:
                    row.pop()

    def since(self, time):
        """The range of places since a time, or None when the bar has not moved since then."""
        k = bisect_right(self.time, time)
        size = len(self.time) + 1 - k
        if size == 1:
            return None
        r = size.bit_length() - 1
        return min(self.low[r][k], self.low[r][-1]), max(self.high[r][k], self.high[r][-1])


class Ranges:
    """Unwind with a prepared table. `bad[i, g, j][y]` is the first place of bar j at or above y that
    is forbidden for bar i at one end of its gap g."""

    def __init__(self, machine, start):
        self.bars = [Track(x) for x in start]
        self.near = [[] for _ in machine.sizes]
        self.bad, self.looks, self.now = {}, 0, 0
        for pair in machine.allowed:
            for i, j in (pair, pair[::-1]):
                self.near[i].append(j)
                for g in range(machine.sizes[i] - 1):
                    first = [machine.sizes[j]] * (machine.sizes[j] + 1)
                    for y in reversed(range(machine.sizes[j])):
                        ok = machine.fits(i, g, j, y) and machine.fits(i, g + 1, j, y)
                        first[y] = first[y + 1] if ok else y
                    self.bad[i, g, j] = first

    def reaches(self, i, g, time):
        for j in self.near[i]:
            self.looks += 1
            span = self.bars[j].since(time)
            if span and self.bad[i, g, j][span[0]] <= span[1]:
                return False
        return True

    def feed(self, step):
        i, g, up = step
        own = self.bars[i]
        self.now += 1
        if own.step and own.step[-1] == (i, g, -up) and self.reaches(i, g, own.time[-1]):
            own.pop()
        else:
            own.push(self.now, step, g + (up == 1))

    def row(self):
        return [s for _, s in sorted((t, s) for b in self.bars for t, s in zip(b.time, b.step))]


def stacks(machine, play):
    s = Stacks(machine)
    for step in play:
        s.feed(step)
    return s


def same_kind(machine, play, other):
    """Two plays from one pose deform into each other."""
    return stacks(machine, play).key() == stacks(machine, other).key()


def shrinks(machine, play):
    """A closed play can be shrunk to nothing."""
    return stacks(machine, play).empty()


def words(play):
    return " ".join("ABCDEFGH"[i] + ("+" if up == 1 else "-") + str(g + (up == 1)) for i, g, up in play)


def example():
    """Two bars with places 0, 1, 2 and a post that forbids only the pair (2, 2)."""
    pairs = set(product(range(3), repeat=2)) - {(2, 2)}
    return Machine([3, 3], {(0, 1): pairs})


def main():
    m = example()
    up = lambda i, g: (i, g, 1)
    down = lambda i, g: (i, g, -1)
    wander = [up(0, 0), up(1, 0), up(0, 1), down(0, 1), up(1, 1), down(0, 0), down(1, 1), down(1, 0)]
    print("A play that returns:", words(wander))
    play = []
    for step in reversed(wander):
        play = push(m, step, play)
        print("  put", words([step]).ljust(4), "in front:", words(play) or "nothing")
    print("It shrinks to nothing:", shrinks(m, wander))
    post = Machine([3, 3], {(0, 1): set(product(range(3), repeat=2)) - {(1, 1)}})
    around = [up(0, 0), up(0, 1), up(1, 0), up(1, 1), down(0, 1), down(0, 0), down(1, 1), down(1, 0)]
    print("Around a post at (1, 1):", words(around))
    print("It unwinds to:", words(unwind(post, around)))


if __name__ == "__main__":
    main()
