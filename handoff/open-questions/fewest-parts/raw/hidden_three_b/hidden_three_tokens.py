#!/usr/bin/env python3
"""At least one of k plain switches is on, with k + O(sqrt(k log k)) hidden bars of three places each.

Every hidden bar has the places 0, 1, 2 on a straight track.  Two kinds of data describe a machine:

  need[b, a]   the switch that must be on while hidden bar b stands at place a
  clash        pairs of places ((b, a), (c, e)) of two different hidden bars that exclude each other

A plan is a list of stars.  Star i is a pair (centre, set of leaves) and belongs to switch i.  tokens(plan) builds the
machine of research/bars/hidden_three_tokens.md.  faults(machine) tests exactness directly from need and clash.

  python3 -B lab/hidden_three_tokens.py --plane 5     counts for the plan from a projective plane of prime order
  python3 -B lab/hidden_three_tokens.py --random 200  counts for a random plan with 200 centres and 200 leaves
"""
import argparse
import random


class Machine:
    def __init__(self, switches):
        self.switches, self.names, self.need, self.clash = switches, [], {}, set()

    def bar(self, name):
        self.names.append(name)
        return len(self.names) - 1

    def hit(self, p, q):
        assert p[0] != q[0]
        self.clash.add((p, q))
        self.clash.add((q, p))


def separated(plan):
    """No leaf set lies inside the leaves of another centre, and the leaf sets of one centre are disjoint and not empty."""
    near = {}
    for c, leaves in plan:
        if not leaves or near.setdefault(c, set()) & set(leaves):
            return False
        near[c] |= set(leaves)
    return all(c == d or not set(leaves) <= near[d] for c, leaves in plan for d in near)


def lock(m, names):
    """A conditional lock on n >= 2 bars.  Place 2 is "up".  If neither of the first two bars may stand at 0, some bar is up.
    Returns the bars of the names and the two entry places.  Uses n-2 further bars."""
    n = len(names)
    first = m.bar(names[0])
    bars, entry = [first], [(first, 0)]
    before = first
    for j in range(1, n):
        if j < n - 1:
            link = m.bar(f"{names[j]}+")
        b = m.bar(names[j]) if j < n - 1 else None
        if j == n - 1:
            last = m.bar(names[j])
            bars.append(last)
            m.hit((before, 1), (last, 1))
            if j == 1:
                entry.append((last, 0))
            else:
                m.hit((link, 2), (last, 0))
            break
        # `link` at 2 asks the following bars for help
        m.hit((before, 1), (link, 1))
        if j == 1:
            entry.append((link, 0))
        else:
            m.hit((old, 2), (link, 0))
        m.hit((link, 2), (b, 0))
        bars.append(b)
        before, old = b, link
    return bars, entry


def tokens(plan):
    assert separated(plan)
    centres = sorted({c for c, _ in plan})
    leaves = sorted({x for _, s in plan for x in s})
    assert len(centres) >= 2 and len(leaves) >= 2
    near = {c: set() for c in centres}
    for c, s in plan:
        near[c] |= set(s)
    m = Machine(len(plan))
    up, entries = [], []
    for token in "AB":
        a, e = lock(m, [f"{token}{c}" for c in centres])
        b, f = lock(m, [f"{token}.{x}" for x in leaves])
        up.append((dict(zip(centres, a)), dict(zip(leaves, b))))
        entries.append(e + f)
        for c in centres:
            for x in leaves:
                if x not in near[c]:
                    m.hit((up[-1][0][c], 2), (up[-1][1][x], 2))
    for p in entries[0]:
        for q in entries[1]:
            m.hit(p, q)
    for i, (c, s) in enumerate(plan):
        b = m.bar(f"switch {i}")
        m.need[b, 2] = i
        for a, l in up:
            m.hit((b, 0), (a[c], 2))
            for x in s:
                m.hit((b, 1), (l[x], 2))
    return m


def poses(m):
    """All legal poses of the hidden bars with the set of switches that they need, as a dictionary."""
    n, out = len(m.names), {}
    back = [[[(c, e) for c in range(b) for e in range(3) if ((b, a), (c, e)) in m.clash] for a in range(3)] for b in range(n)]
    pose = [0] * n

    def go(b, mask):
        if b == n:
            out[tuple(pose)] = mask
            return
        for a in range(3):
            if all(pose[c] != e for c, e in back[b][a]):
                pose[b] = a
                i = m.need.get((b, a))
                go(b + 1, mask if i is None else mask | 1 << i)
        pose[b] = 0

    go(0, 0)
    return out


def faults(m):
    """Empty exactly when the machine is exact for "at least one of the switches is on"."""
    everything, bad = poses(m), []
    if any(mask == 0 for mask in everything.values()):
        bad.append("all off is possible")
    number = {p: i for i, p in enumerate(everything)}
    masks = list(everything.values())
    steps = [[number[q] for b in range(len(p)) for a in (p[b] - 1, p[b] + 1) if 0 <= a <= 2
              for q in (p[:b] + (a,) + p[b + 1:],) if q in number] for p in everything]
    for wanted in range(1, 1 << m.switches):
        left = {i for i, mask in enumerate(masks) if mask & ~wanted == 0}
        if not left:
            bad.append(f"{wanted:b} has no pose")
            continue
        stack = [left.pop()]
        while stack:
            for j in steps[stack.pop()]:
                if j in left:
                    left.discard(j)
                    stack.append(j)
        if left:
            bad.append(f"{wanted:b} falls apart")
    # A switch may be turned on or off whenever no hidden bar needs it, so these two tests give all single changes.
    return bad


def plane(p):
    """Lines and points of the projective plane of prime order p.  Every line is cut into pairs of points."""
    points = [(1, a, b) for a in range(p) for b in range(p)] + [(0, 1, a) for a in range(p)] + [(0, 0, 1)]
    plan = []
    for line in points:
        on = [i for i, q in enumerate(points) if sum(u * v for u, v in zip(line, q)) % p == 0]
        pairs = [on[i:i + 2] for i in range(0, len(on), 2)]
        if len(pairs[-1]) == 1:
            pairs[-2] += pairs.pop()
        plan += [(points.index(line), frozenset(s)) for s in pairs]
    return plan


def coin(n, t, seed=0):
    """n centres, n leaves, every pair joined with probability one half, leaf sets of size t.  Bad sets are merged or dropped."""
    rnd, near = random.Random(seed), []
    for c in range(n):
        near.append([x for x in range(n) if rnd.random() < .5])
    sets = [set(a) for a in near]
    plan = []
    for c, a in enumerate(near):
        rnd.shuffle(a)
        for i in range(0, len(a) - t + 1, t):
            s = frozenset(a[i:i + t])
            if all(d == c or not s <= sets[d] for d in range(n)):
                plan.append((c, s))
    return plan


def size(plan):
    """Number of switches and of hidden bars."""
    c, l = len({c for c, _ in plan}), len({x for _, s in plan for x in s})
    return len(plan), len(plan) + 4 * (c + l) - 8


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--plane", type=int, metavar="P")
    parser.add_argument("--random", type=int, metavar="N")
    args = parser.parse_args()
    if args.plane:
        plan = plane(args.plane)
        print("separated:", separated(plan), "switches, hidden bars:", *size(plan))
    if args.random:
        for t in range(2, 20):
            plan = coin(args.random, t)
            k, m = size(plan)
            print("leaf sets of", t, "switches", k, "hidden bars", m, "ratio", round(m / max(k, 1), 3))
