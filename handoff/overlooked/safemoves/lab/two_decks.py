#!/usr/bin/env python3
"""Any machine of straight bars with rules between pairs, rebuilt in two decks.

The bars of the machine lie side by side in the lower deck and never touch.  Bars with two positions lie across them in the
upper deck.  A crossing bar reserves a place.  At 0 it closes the place for its owner.  At 1 it keeps every other bar away
from the positions that may not meet it.  The player reserves, moves and releases.  The plays of the old bars stay the same
(research/bars/relay_bars.md, proofs/TwoDecks.lean).

  python -B lab/two_decks.py                     three parallel bars of which no two may stand in the middle
  python -B lab/two_decks.py my_puzzle.json      your own list
  python -B lab/two_decks.py --crossbar          the same board as input for lab/crossbar.py

A file holds {"sizes": [3, 3, 3], "blocked": [[0, 1, 1, 1]], "start": [0, 0, 0], "goal": [2, 2, 2]}.  An entry [i, a, j, b]
of "blocked" says that bar i at a and bar j at b may not occur together.  Everything is counted from 0.
"""
import argparse
import json
from collections import deque
from itertools import combinations
from pathlib import Path

DEMO = {"sizes": [3, 3, 3], "blocked": [[0, 1, 1, 1], [0, 1, 2, 1], [1, 1, 2, 1]], "start": [0, 0, 0], "goal": [2, 2, 2]}


def check(data):
    for i, a, j, b in data["blocked"]:
        if i == j or not (0 <= a < data["sizes"][i] and 0 <= b < data["sizes"][j]):
            raise ValueError(f"Check the blocked pair {[i, a, j, b]}.")
    for name in ("start", "goal"):
        pose = data[name]
        if len(pose) != len(data["sizes"]) or any(not 0 <= a < n for a, n in zip(pose, data["sizes"])) or any(
                pose[i] == a and pose[j] == b for i, a, j, b in data["blocked"]):
            raise ValueError(f"The {name} is not a legal pose.")


def reservations(sizes, blocked):
    """The crossing bars, each as (owner, its places, {(other bar, position)}).

    Owners are bars that together meet every contact, chosen so that few crossing bars are needed.  Places of an owner that
    exclude the same positions share a crossing bar.  More than 16 bars with contacts all become owners."""
    pairs = {(i, a, j, b) for i, a, j, b in blocked} | {(j, b, i, a) for i, a, j, b in blocked}
    touching = {(i, j) for i, _, j, _ in pairs}
    bars = sorted({i for i, _ in touching})

    def rows(i, others):
        """Places of bar i with equal contacts to the other bars."""
        found = {}
        for a in range(sizes[i]):
            if near := frozenset((j, b) for k, x, j, b in pairs if (k, x) == (i, a) and j in others):
                found.setdefault(near, []).append(a)
        return [(i, tuple(places), set(near)) for near, places in found.items()]

    best = None
    groups = (set(c) for k in range(len(bars) + 1) for c in combinations(bars, k)) if len(bars) <= 16 else [set(bars)]
    for owners in groups:
        if all(i in owners or j in owners for i, j in touching):
            deck = [w for i in sorted(owners) for w in rows(i, {j for j in range(len(sizes)) if j not in owners or j > i})]
            if best is None or len(deck) < len(best):
                best = deck
    return best


def decks(data):
    """The two decks as input for lab/crossbar.py.  Start and goal reserve just the places that are occupied."""
    sizes = data["sizes"]
    upper = reservations(sizes, data["blocked"])
    cells = {}
    for k, (i, places, near) in enumerate(upper):
        cells[i, k] = [[a, 0] for a in places]
        for j, b in sorted(near):
            cells.setdefault((j, k), []).append([b, 1])

    def rest(pose):
        return list(pose) + [int(pose[i] in places) for i, places, _ in upper]

    return {"sizes": sizes + [2] * len(upper), "rows": len(sizes), "start": rest(data["start"]), "goal": rest(data["goal"]),
            "crossings": [[i, k, pairs] for (i, k), pairs in sorted(cells.items())]}


def distance(sizes, blocked, start, goal, count=None):
    """Fewest moves from start to goal.  If count is given, only moves of the first count bars are counted.  None if there
    is no play."""
    meets = {}
    for i, a, j, b in blocked:
        meets.setdefault((i, a), set()).add((j, b))
        meets.setdefault((j, b), set()).add((i, a))
    start, goal, far = tuple(start), tuple(goal), {tuple(start): 0}
    todo = deque([start])
    while todo:
        p = todo.popleft()
        if p == goal:
            return far[p]
        for i, a in enumerate(p):
            for b in (a - 1, a + 1):
                if 0 <= b < sizes[i] and not any(p[j] == c for j, c in meets.get((i, b), ())):
                    q, free = p[:i] + (b,) + p[i + 1:], count is not None and i >= count
                    cost = far[p] + (not free)
                    if q not in far or cost < far[q]:
                        far[q] = cost
                        (todo.appendleft if free else todo.append)(q)
    return None


def contacts(board):
    """The blocked pairs of a board for lab/crossbar.py."""
    return [(i, a, board["rows"] + k, c) for i, k, pairs in board["crossings"] for a, c in pairs]


def report(data):
    board = decks(data)
    rows, upper = board["rows"], reservations(data["sizes"], data["blocked"])
    out = [f"{rows} bars side by side and {len(upper)} bars with two positions across them."]
    for k, (i, places, near) in enumerate(upper):
        others = ", ".join(f"bar {j} at {b}" for j, b in sorted(near))
        out.append(f"  Crossing bar {k}: at 0 it blocks bar {i} at {', '.join(map(str, places))}. At 1 it blocks {others}.")
    far = distance(data["sizes"], data["blocked"], data["start"], data["goal"])
    if far is None:
        out.append("The goal cannot be reached, before or after.")
    else:
        same = distance(board["sizes"], contacts(board), board["start"], board["goal"], rows)
        all_ = distance(board["sizes"], contacts(board), board["start"], board["goal"])
        out.append(f"Shortest play: {far} moves before. In two decks {all_} moves, and at least {same} moves of the old bars.")
    return "\n".join(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("puzzle", nargs="?", type=Path, help="JSON file")
    parser.add_argument("--crossbar", action="store_true", help="print the input for lab/crossbar.py")
    args = parser.parse_args()
    puzzle = json.loads(args.puzzle.read_text(encoding="utf-8")) if args.puzzle else DEMO
    check(puzzle)
    print(json.dumps(decks(puzzle)) if args.crossbar else report(puzzle))
