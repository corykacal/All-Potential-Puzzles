#!/usr/bin/env python3
"""Compare stacks of tracks before and after every joint is cut into shorter steps.

  python3 -B lab/subdivide_tracks.py 3121,3231 3131        one comparison at height 4
  python3 -B lab/subdivide_tracks.py 3121,3231 3131,323121 --all-fail --first
  python3 -B lab/subdivide_tracks.py --examples

A track is named by its turning heights, as in research/boards/discriminators.md. Records use
U and D for one step up or down. u and d are peeks: a short excursion that returns at once.
"""
import argparse
from collections import deque


class Graph:
    """Stations with heights, joints between neighboring heights, one start, one goal."""

    def __init__(self, height, joints, start, goal):
        self.height, self.start, self.goal = dict(height), start, goal
        self.up = {v: set() for v in height}
        self.down = {v: set() for v in height}
        for a, b in joints:
            if height[a] > height[b]:
                a, b = b, a
            if height[b] != height[a] + 1:
                raise ValueError("a joint must join neighboring heights")
            self.up[a].add(b)
            self.down[b].add(a)

    def joints(self):
        return [(a, b) for a in self.up for b in self.up[a]]

    def move(self, places, command):
        if command == "U":
            return frozenset(b for a in places for b in self.up[a])
        if command == "D":
            return frozenset(b for a in places for b in self.down[a])
        side = self.up if command == "u" else self.down
        return frozenset(a for a in places if side[a])

    def solves(self, record):
        places = frozenset([self.start])
        for command in record:
            places = self.move(places, command)
        return self.goal in places

    def cut(self, widths):
        """Replace each joint between heights j and j+1 by widths[j] steps."""
        base = [0]
        for w in widths:
            base.append(base[-1] + w)
        height = {("old", v): base[h] for v, h in self.height.items()}
        joints = []
        for a, b in self.joints():
            j = self.height[a]
            chain = [("old", a)] + [(a, b, k) for k in range(1, widths[j])] + [("old", b)]
            for k, p in enumerate(chain):
                height[p] = base[j] + k
            joints += list(zip(chain, chain[1:]))
        return Graph(height, joints, ("old", self.start), ("old", self.goal))


def track(turns, top):
    """The path from height 0 to the top that turns at the listed heights."""
    line = [0]
    for target in [int(c) for c in turns] + [top]:
        while line[-1] != target:
            line.append(line[-1] + (1 if target > line[-1] else -1))
    return Graph(dict(enumerate(line)), [(i, i + 1) for i in range(len(line) - 1)],
                 0, len(line) - 1)


def record_against(sources, rivals, top, commands="UD", first=False):
    """A shortest record that solves every source and fails on every rival, or None.

    With first=True the record ends at its first arrival at the top and never returns to
    height 0. Peeks at the two outer heights are then impossible.
    """
    begin = (tuple(frozenset([g.start]) for g in list(sources) + list(rivals)), 0)
    came = {begin: None}
    queue = deque([begin])
    n = len(sources)
    while queue:
        state = queue.popleft()
        sets, height = state
        if (height == top and all(g.goal in s for g, s in zip(sources, sets)) and
                all(g.goal not in s for g, s in zip(rivals, sets[n:]))):
            out = []
            while came[state]:
                state, c = came[state]
                out.append(c)
            return "".join(reversed(out))
        if first and (height == top or (height == 0 and state != begin)):
            continue
        for c in commands:
            if first and height == 0 and c in "ud":
                continue
            moved = tuple(g.move(s, c) for g, s in zip(list(sources) + list(rivals), sets))
            if not all(moved[:n]):
                continue
            state2 = (moved, height + {"U": 1, "D": -1}.get(c, 0))
            if state2 not in came:
                came[state2] = (state, c)
                queue.append(state2)
    return None


def product(sources):
    """The part of the joint graph that can be reached from the common start."""
    start = tuple(g.start for g in sources)
    goal = tuple(g.goal for g in sources)
    height, joints, queue = {start: 0}, [], [start]
    for v in queue:
        for name, step in (("up", 1), ("down", -1)):
            rows = [()]
            for g, x in zip(sources, v):
                rows = [r + (y,) for r in rows for y in getattr(g, name)[x]]
            for w in rows:
                if w not in height:
                    height[w] = height[v] + step
                    queue.append(w)
                if step == 1:
                    joints.append((v, w))
    return None if goal not in height else Graph(height, joints, start, goal)


def map_or_record(sources, target):
    """Theorem 3 of the note, for a target whose stations are 0..n along the track.

    Returns ("map", f) with f from the joint graph to the target, or ("record", W) with an
    ordinary record W that solves all sources and fails on the target, or ("empty", None).
    Only the least possible station is stored, so the work is at most the product of the two
    numbers of stations.
    """
    joint = product(sources)
    if joint is None:
        return "empty", None
    n = target.goal

    def least(v, m, side):
        h = joint.height[v]
        options = [b for a in range(m, n + 1) if target.height[a] == h
                   for b in getattr(target, side)[a]]
        return min(options) if options else None

    begin = (joint.start, 0)
    came, queue = {begin: None}, deque([begin])

    def path(state):
        out = []
        while came[state]:
            state, c = came[state]
            out.append(c)
        return "".join(reversed(out))

    while queue:
        v, m = state = queue.popleft()
        for side, c in (("up", "U"), ("down", "D")):
            if not getattr(joint, side)[v]:
                continue
            k = least(v, m, side)
            for w in getattr(joint, side)[v]:
                if k is None:
                    return "record", path(state) + c + way(joint, w, joint.goal)
                if (w, k) not in came:
                    came[(w, k)] = (state, c)
                    queue.append((w, k))
    f = {}
    for v, m in came:
        f[v] = max(m, f.get(v, 0))
    return "map", f


def way(graph, a, b):
    """A shortest walk from a to b as a record."""
    came, queue = {a: ""}, deque([a])
    while queue:
        v = queue.popleft()
        if v == b:
            return came[v]
        for side, c in ((graph.up, "U"), (graph.down, "D")):
            for w in side[v]:
                if w not in came:
                    came[w] = came[v] + c
                    queue.append(w)
    raise ValueError("no walk")


def is_map(joint, target, f):
    return (f[joint.start] == target.start and f[joint.goal] == target.goal and
            all(f[b] in target.up[f[a]] for a, b in joint.joints()))


def loop_example():
    """Height 4. A track with a one-step dead end, and a track with one closed loop."""
    source = Graph(dict(s=0, a=1, v=2, c=3, b=1, d=2, e=3, t=4),
                   ["sa", "av", "vc", "vb", "bd", "de", "et"], "s", "t")
    target = Graph(dict(s=0, a=1, v=2, c=3, x=2, y=2, b=1, d=2, e=3, t=4),
                   ["sa", "av", "vc", "cx", "xb", "ay", "yb", "bd", "de", "et"], "s", "t")
    return source, target


def examples():
    source, target = loop_example()
    print("one closed loop, ordinary record:", record_against([source], [target], 4))
    print("one closed loop, with peeks:     ", record_against([source], [target], 4, "UDud"))
    for j in range(4):
        w = [2 if k == j else 1 for k in range(4)]
        print("  widths", w, record_against([source.cut(w)], [target.cut(w)], 5))
    good = [track("3121", 4), track("3231", 4)]
    bad = [track("3131", 4), track("323121", 4)]
    print("two rivals, first arrival, ordinary:", record_against(good, bad, 4, first=True))
    print("two rivals, may touch the ends:     ", record_against(good, bad, 4))
    print("two rivals, first arrival, peeks:   ", record_against(good, bad, 4, "UDud", True))
    for mask in range(16):
        w = [2 if mask >> k & 1 else 1 for k in range(4)]
        r = record_against([g.cut(w) for g in good], [g.cut(w) for g in bad], sum(w), first=True)
        print("  widths", w, r)


def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("solve", nargs="?", help="turning strings that the record must solve")
    p.add_argument("fail", nargs="?", help="turning strings compared with them")
    p.add_argument("--top", type=int, default=4)
    p.add_argument("--all-fail", action="store_true", help="one record must fail on all")
    p.add_argument("--first", action="store_true", help="stop at the first arrival")
    p.add_argument("--examples", action="store_true")
    a = p.parse_args()
    if a.examples or not a.solve:
        return examples()
    good = [track(t, a.top) for t in a.solve.split(",")]
    bad = [track(t, a.top) for t in a.fail.split(",")]
    for group in ([bad] if a.all_fail else [[b] for b in bad]):
        print("ordinary:  ", record_against(good, group, a.top, "UD", a.first))
        print("with peeks:", record_against(good, group, a.top, "UDud", a.first))


if __name__ == "__main__":
    main()
