#!/usr/bin/env python3
"""Will greedy play solve this bar puzzle?  Reads a contact list and answers.

Bars slide one position at a time and some pairs of positions are blocked.  A contact is a corner when it blocks exactly
the poses with one bar at or beyond a position and another bar at or beyond a position, in chosen directions.  If every
contact is a corner, a player who knows the goal position of every bar cannot go wrong.  Any legal move toward the goal is
the start of a shortest play (research/bars/three_positions.md, corner contacts).  The converse also holds.
If some contact is not a corner and the blocked positions matter, some goal has a start without any helpful move.

  python -B lab/greedy_warning.py                 the examples
  python -B lab/greedy_warning.py --list          names of the examples
  python -B lab/greedy_warning.py cam_bank        one example
  python -B lab/greedy_warning.py my_puzzle.json  your own list

A file holds {"sizes": [2, 3], "blocked": [[0, 0, 1, 1]], "start": [0, 0], "goal": [0, 2]}.  An entry [i, a, j, b] of
"blocked" says that bar i at a and bar j at b collide.  Bars and positions are counted from 0.  "start" and "goal" may be
left out.  Write null in the goal for a bar whose last position does not matter.  A board of bars on lanes may be given as
{"side": 6, "bars": [["x", 2, 2], ["y", 3, 2]], "start": [1, 2], "goal": [4, null]} with axis, lane and length of each bar.
"""
import argparse
import json
import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pair_gates as pg  # noqa: E402

SIDES = tuple(product((-1, 1), repeat=2))


def loose(rows, columns, blocked):
    """Blocked pairs that lie in no corner that is blocked as a whole.  Empty exactly when the contact consists of corners."""
    return [(a, b) for a, b in sorted(blocked) if not any(corner(rows, columns, blocked, a, b, u, v) for u, v in SIDES)]


def corner(rows, columns, blocked, a, b, u, v):
    """Is everything at or beyond a and at or beyond b blocked, where u and v are the directions?"""
    return all((x, y) in blocked for x in (range(a, rows) if u > 0 else range(a + 1))
               for y in (range(b, columns) if v > 0 else range(b + 1)))


def loose_contacts(machine):
    """All pairs of bars with blocked positions outside corners."""
    out = {}
    for (i, j), cells in sorted(machine.studs.items()):
        if left := loose(machine.sizes[i], machine.sizes[j], cells):
            out[i, j] = left
    return out


def steps(pose):
    for i, a in enumerate(pose):
        yield pose[:i] + (a - 1,) + pose[i + 1:]
        yield pose[:i] + (a + 1,) + pose[i + 1:]


def distances(machine, start, limit=300000):
    """Number of moves to each pose that can be reached, or None beyond the limit."""
    meets = [[(j, {a: {b for x, b in cells if x == a} for a in range(machine.sizes[i])})
              for (k, j), cells in machine.studs.items() if k == i]
             + [(k, {b: {a for a, y in cells if y == b} for b in range(machine.sizes[i])})
                for (k, j), cells in machine.studs.items() if j == i] for i in range(len(machine.sizes))]
    start = tuple(start)
    if not all(0 <= a < n for a, n in zip(start, machine.sizes)) or any(
            start[j] in hit[start[i]] for i, near in enumerate(meets) for j, hit in near):
        raise ValueError("The start is not a legal pose.")
    far, todo = {start: 0}, [start]
    for p in todo:
        for i, a in enumerate(p):
            for b in (a - 1, a + 1):
                if 0 <= b < machine.sizes[i] and not any(p[j] in hit[b] for j, hit in meets[i]):
                    q = p[:i] + (b,) + p[i + 1:]
                    if q not in far:
                        if len(far) == limit:
                            return None
                        far[q] = far[p] + 1
                        todo.append(q)
    return far


def gap(p, q):
    return sum(abs(a - b) for a, b in zip(p, q))


def helpful(poses, here, goal):
    return [q for q in steps(here) if q in poses and gap(q, goal) < gap(here, goal)]


def trap(poses):
    """None if a helpful move exists from every pose of this connected piece toward every other.  Otherwise (pose, goal)
    without any helpful move.

    There is none exactly when every pair of positions that no pose shows lies in a corner that no pose shows.  A missing
    pair outside such corners has poses on both sides on one line, and greedy play between those two gets stuck."""
    if not poses:
        return None
    bars = len(next(iter(poses)))
    for i in range(bars):
        for j in range(i + 1, bars):
            shown = {}
            for p in poses:
                shown.setdefault((p[i], p[j]), p)
            for line in (0, 1):
                seen = {}
                for pair in shown:
                    seen.setdefault(pair[line], []).append(pair[1 - line])
                for at, places in seen.items():
                    places.sort()
                    for low, high in zip(places, places[1:]):
                        if high > low + 1:
                            here, goal = (shown[(at, c) if line == 0 else (c, at)] for c in (low, high))
                            while more := helpful(poses, here, goal):
                                here = more[0]
                            return here, goal
    return None


def lanes(side, bars, start):
    """The contact list of bars on lanes of a square board.  Two bars on one lane keep their order."""
    where = [set() for _ in bars]

    def cells(bar, t):
        axis, lane, length = bar
        return {(k, lane) if axis == "x" else (lane, k) for k in range(t, t + length)}

    machine = pg.Machine([side - length + 1 for _, _, length in bars], [], {}, [chr(65 + i) for i in range(len(bars))])
    for i, one in enumerate(bars):
        where[i] = [cells(one, t) for t in range(machine.sizes[i])]
        for j in range(i):
            other, row = bars[j], one[:2] == bars[j][:2]
            for a, b in product(range(machine.sizes[j]), range(machine.sizes[i])):
                if where[j][a] & where[i][b] or row and (a < b) != (start[j] < start[i]):
                    machine.add(j, a, i, b)
    return machine


def rings(n):
    """Bars with positions 0, 1, 2.  Bar i may be halfway only if bar i-1 is at 2 and all bars before that are at 0."""
    machine = pg.Machine([3] * n, [], {})
    for i in range(n):
        for j in range(i):
            for a in range(3):
                if a != (2 if j == i - 1 else 0):
                    machine.add(j, a, i, 1)
    return machine


SITE = [["x", 2, 2], ["y", 3, 2], ["y", 0, 3], ["x", 0, 3], ["x", 3, 3], ["y", 4, 3], ["y", 1, 2], ["y", 2, 2], ["x", 5, 2],
        ["y", 5, 2], ["y", 5, 2]]     # the slider puzzle of the website with number 42, one board and four starts
STARTS = [[1, 1, 0, 2, 0, 3, 0, 4, 0, 0, 4], [1, 1, 1, 3, 1, 2, 4, 0, 2, 2, 4], [1, 1, 3, 2, 1, 1, 4, 4, 3, 0, 2],
          [1, 2, 0, 2, 0, 1, 0, 4, 3, 1, 3]]


def site(level):
    start = STARTS[level]
    return lanes(6, SITE, start), start, [4] + [None] * 10


EXAMPLES = {
    "pin": ("The smallest contact that is not a corner", lambda: (pg.Machine([2, 3], [], {(0, 1): [(0, 1)]}), [1, 2], [0, 0])),
    "two_places": ("Six bars with two positions in a row of contacts", lambda: (
        pg.Machine([2] * 6, [], {(i, i + 1): [(1, 0)] for i in range(5)}), [0] * 6, [1] * 6)),
    "arrow_chain": ("At least one of four bars is on", lambda: (pg.arrow_chain(4), [1, 0, 0, 0], [0, 1, 2, 2])),
    "cam_bank": ("The Cam Bank with four straight bars", lambda: (pg.cam_bank_rail(), [0, 0, 0, 0], [1, 4, 0, 0])),
    "rings": ("Four rings with three positions", lambda: (rings(4), [0] * 4, [0, 0, 0, 2])),
    **{f"slider_{k}": (f"The slider puzzle of the website, number 42, level {k}", lambda k=k: site(k)) for k in range(4)},
}


def nearest(far, start, goal):
    """The nearest pose that agrees with the goal where the goal says something.  Among these, one with the fewest moves back."""
    fits = [p for p in far if all(g is None or a == g for a, g in zip(p, goal))]
    return min(fits, key=lambda p: (far[p], -gap(start, p), p), default=None)


def report(machine, start=None, goal=None, limit=300000):
    """The answer in words."""
    names, bad = machine.names, loose_contacts(machine)
    count, out = machine.stud_count(), []
    if bad:
        out.append(f"{len(machine.studs)} pairs of bars touch. In {len(bad)} of them some contact is not a corner:")
        for (i, j), cells in bad.items():
            out.append(f"  {names[i]} and {names[j]} at " + ", ".join(f"({a},{b})" for a, b in cells))
    else:
        out.append(f"Every contact is a corner ({count} blocked pairs of positions between {len(machine.studs)} pairs of bars).")
    far = distances(machine, start, limit) if start is not None else None
    stuck = trap(far) if far and bad else None
    if not bad or far and not stuck:
        if bad:
            out.append("From this start those contacts never matter. The machine plays like one with corners alone.")
        out.append("WARNING. Greedy play solves this puzzle. Any legal move of a bar toward its goal position is right, and no "
                   "bar ever moves back.")
        out.append("For depth add a contact that is not a corner. A bar that is blocked only in the middle of its track, "
                   "while another bar stands at an end, is enough.")
    elif stuck:
        here, aim = stuck
        out.append(f"Greedy play can fail. For example, going from {here} to {aim} the distances add up to {gap(here, aim)}, no move toward "
                   f"the goal is legal, and the shortest play has {distances(machine, here, limit)[aim]} moves.")
    elif start is None:
        out.append("Give a start to find out whether these contacts matter.")
    else:
        out.append(f"More than {limit} poses can be reached. Whether these contacts matter was not decided.")
    if far and goal is not None:
        last = nearest(far, start, goal)
        if last is None:
            out.append("The goal cannot be reached from the start.")
        else:
            out.append(f"Shortest play from start to goal: {far[last]} moves. The distances add up to {gap(start, last)}, so "
                       f"{(far[last] - gap(start, last)) // 2} moves go back.")
    return "\n".join(out)


def load(text):
    data = json.loads(text)
    if "side" in data:
        machine = lanes(data["side"], data["bars"], data["start"])
    else:
        machine = pg.Machine(data["sizes"], [], {})
        for i, a, j, b in data["blocked"]:
            if i == j or not (0 <= a < machine.sizes[i] and 0 <= b < machine.sizes[j]):
                raise ValueError(f"Check the blocked pair {[i, a, j, b]}.")
            machine.add(i, a, j, b)
    return machine, data.get("start"), data.get("goal")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("puzzle", nargs="*", help="names of examples or JSON files")
    parser.add_argument("--list", action="store_true", help="list the examples")
    parser.add_argument("--limit", type=int, default=300000, help="most poses to visit")
    args = parser.parse_args()
    if args.list:
        for name, (title, _) in EXAMPLES.items():
            print(f"{name:12} {title}")
        raise SystemExit
    for name in args.puzzle or EXAMPLES:
        title, puzzle = EXAMPLES[name] if name in EXAMPLES else (name, lambda: load(Path(name).read_text(encoding="utf-8")))
        print(title)
        print("  " + report(*puzzle(), limit=args.limit).replace("\n", "\n  ") + "\n")
