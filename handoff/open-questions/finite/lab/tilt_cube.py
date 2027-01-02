"""The tilt cube in plain Python: a slow second solver for lab/tilt_cube.cpp.

    python -B lab/tilt_cube.py MAZE MAZE MAZE HOME HOME HOME [--walk]

A maze is one digit per cell, row by row: 1 opens toward the next column, 2
toward the next row. Maze a lies on the positive side of axis a, its columns run
along axis a+1 and its rows along axis a+2. Sides are pairs (axis, +1 or -1). The
start stands on the negative side of axis 2 with each ball in the last cell.

Here a ball is moved by its coordinates and its walls are kept as a set of pairs
of cells. The C++ program uses masks and tables, so the two share only the rules.
"""
import heapq
import sys
from collections import deque
from itertools import product

SIDES = [(axis, sign) for axis in range(3) for sign in (-1, 1)]
TIP, DEEP, LIGHT = "tip", "deep lean", "light lean"
ALL = (TIP, DEEP, LIGHT)


def passages(digits):
    """The pairs of joined cells, each cell as (column, row)."""
    n = round(len(digits) ** 0.5)
    out = set()
    for i, d in enumerate(digits):
        c, r = i % n, i // n
        for bit, other in ((1, (c + 1, r)), (2, (c, r + 1))):
            if int(d) & bit:
                out |= {((c, r), other), (other, (c, r))}
    return out


class Cube:
    def __init__(self, mazes):
        self.n = round(len(mazes[0]) ** 0.5)
        self.join = [passages(m) for m in mazes]
        self.memo = {}

    def next(self, a, cell, side):
        """The neighbor of a cell toward a side, or None at a wall."""
        axis, sign = side
        c, r = cell
        if axis == (a + 1) % 3:
            to = (c + sign, r)
        elif axis == (a + 2) % 3:
            to = (c, r + sign)
        else:
            return None
        return to if (cell, to) in self.join[a] else None

    def pull(self, a, cell, old, new):
        key = a, cell, old, new
        if key not in self.memo:
            at = cell
            while new[0] != a:
                to = (self.next(a, at, old) if old[0] != a else None) or self.next(a, at, new)
                if to is None:
                    break
                at = to
            self.memo[key] = at
        return self.memo[key]

    def moves(self, state, kinds=ALL):
        side, balls = state
        for new in SIDES:
            if new[0] == side[0]:
                continue
            pulled = tuple(self.pull(a, balls[a], side, new) for a in range(3))
            if TIP in kinds:
                yield TIP, new, (new, pulled)
            if DEEP in kinds:
                yield DEEP, new, (side, pulled)
            if LIGHT in kinds:
                yield LIGHT, new, (side, tuple(balls[a] if a == side[0] else pulled[a] for a in range(3)))

    def start(self):
        return (2, -1), ((self.n - 1, self.n - 1),) * 3

    def reach(self, kinds=ALL):
        dist = {self.start(): 0}
        queue = deque(dist)
        while queue:
            s = queue.popleft()
            for _, _, t in self.moves(s, kinds):
                if t not in dist:
                    dist[t] = dist[s] + 1
                    queue.append(t)
        return dist

    def departures(self, homes, kinds=ALL):
        """Fewest times a ball leaves its target on the way to a win, or None."""
        start, best, queue, tick = self.start(), {self.start(): 0}, [(0, 0, self.start())], 0
        while queue:
            cost, _, s = heapq.heappop(queue)
            if cost > best[s]:
                continue
            if s[1] == homes:
                return cost
            for _, _, t in self.moves(s, kinds):
                new = cost + sum(s[1][a] == homes[a] != t[1][a] for a in range(3))
                if new < best.get(t, 1 << 30):
                    best[t] = new
                    tick += 1
                    heapq.heappush(queue, (new, tick, t))
        return None

    def alone(self, a, states, sides, light=True):
        """Every (side, cell) ball a reaches on its own, standing only on the given sides."""
        seen, queue = set(states), deque(states)
        while queue:
            side, cell = queue.popleft()
            for new in SIDES:
                if new[0] == side[0]:
                    continue
                to, more = self.pull(a, cell, side, new), []
                if new in sides:
                    more.append((new, to))
                if light and a not in (side[0], new[0]):
                    more.append((side, to))
                for t in more:
                    if t not in seen:
                        seen.add(t)
                        queue.append(t)
        return seen

    def shut(self, a, cell, side):
        return side[0] != a and self.next(a, cell, side) is None

    def rests(self, homes):
        """Sides on which all three balls can lie still on their targets."""
        return [s for s in SIDES if all(a == s[0] or self.shut(a, homes[a], s) for a in range(3))]

    def staged(self, homes, light=True):
        """Does the condition of theorem `staged` in proofs/TiltCube.lean hold?"""
        keep = [{s for s in SIDES if s[0] == a or self.shut(a, homes[a], s)} for a in range(3)]
        cells = list(product(range(self.n), repeat=2))

        def sure(a, sides):
            starts = [(s, c) for s in sides for c in cells if s[0] == a or self.shut(a, c, s)]
            return bool(starts) and all(any(c == homes[a] for _, c in self.alone(a, [x], sides, light))
                                        for x in starts)
        return any(sure(a, set(SIDES)) and sure(b, keep[a]) and sure(3 - a - b, keep[a] & keep[b])
                   for a in range(3) for b in range(3) if a != b)


def walk_length(cube, homes, kinds=ALL):
    """Mean number of moves of a player who picks every move at random."""
    import numpy as np
    from scipy.sparse import csr_matrix, identity
    from scipy.sparse.linalg import spsolve
    states = list(cube.reach(kinds))
    live = [s for s in states if s[1] != homes]
    index = {s: i for i, s in enumerate(live)}
    rows, cols, vals = [], [], []
    for s in live:
        out = [t for _, _, t in cube.moves(s, kinds)]
        for t in out:
            if t in index:
                rows.append(index[s]); cols.append(index[t]); vals.append(1 / len(out))
    P = csr_matrix((vals, (rows, cols)), shape=(len(live),) * 2)
    return float(spsolve((identity(len(live), format="csr") - P).tocsc(), np.ones(len(live)))[index[cube.start()]])


def cell(n, k):
    return k % n, k // n


if __name__ == "__main__":
    words = [w for w in sys.argv[1:] if not w.startswith("--")]
    cube = Cube(words[:3])
    homes = tuple(cell(cube.n, int(k)) for k in words[3:6])
    for name, kinds in (("tips", (TIP,)), ("tips and deep leans", (TIP, DEEP)), ("all moves", ALL)):
        dist = cube.reach(kinds)
        wins = [d for s, d in dist.items() if s[1] == homes]
        print(f"{name}: shortest {min(wins) if wins else None}, positions {len(dist)}, "
              f"fewest departures {cube.departures(homes, kinds)}, staged {cube.staged(homes, LIGHT in kinds)}")
    if "--walk" in sys.argv:
        print("random play takes", round(walk_length(cube, homes)), "moves on average")
