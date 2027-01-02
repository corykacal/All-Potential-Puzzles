#!/usr/bin/env python3
"""How many continuous solving rules does a machine need?

A machine is a list of tracks and pair rules.  A track is a dict place -> set of neighbours (a graph).
Rules are {(i, j): set of allowed pairs} for i < j; a missing pair is free.
The space is the union of all segments, squares, cubes, ... with legal corners.

    python -B lab/solving_rules.py --example        two bars, two studs, three rules
    python -B lab/solving_rules.py --dials 4 2      a machine with TC = 4 + 2
    python -B lab/solving_rules.py --machine 101    the head machine on a small tape
"""
import argparse
from collections import deque
from itertools import combinations, product

PRIME = 1000003


# ---------------------------------------------------------------- tracks and pieces

def bar(n):
    """A straight bar with places 0..n-1."""
    return {k: {m for m in (k - 1, k + 1) if 0 <= m < n} for k in range(n)}


def dial(n):
    """A ring with n >= 4 places."""
    return {k: {(k - 1) % n, (k + 1) % n} for k in range(n)}


def legal_step(pose, i, place, rules):
    for j, other in enumerate(pose):
        if j < i and (j, i) in rules and (other, place) not in rules[j, i]:
            return False
        if j > i and (i, j) in rules and (place, other) not in rules[i, j]:
            return False
    return True


def piece(start, tracks, rules):
    """All poses that can be reached from start."""
    seen, queue = {start}, deque([start])
    while queue:
        p = queue.popleft()
        for i, t in enumerate(tracks):
            for q in t[p[i]]:
                r = p[:i] + (q,) + p[i + 1:]
                if r not in seen and legal_step(p, i, q, rules):
                    seen.add(r)
                    queue.append(r)
    return seen


def cubes(poses, tracks, top=None):
    """Cells by dimension.  A cell is a tuple whose entries are places or ordered pairs of places."""
    poses = set(poses)
    order = [{v: k for k, v in enumerate(t)} for t in tracks]
    levels = [[tuple((v,) for v in p) for p in poses]]
    known = {c for c in levels[0]}
    while levels[-1] and (top is None or len(levels) <= top):
        new = set()
        for c in levels[-1]:
            for i, t in enumerate(tracks):
                if len(c[i]) == 1:
                    a = c[i][0]
                    for b in t[a]:
                        if order[i][b] > order[i][a] and c[:i] + ((b,),) + c[i + 1:] in known:
                            new.add(c[:i] + ((a, b),) + c[i + 1:])
        known |= new
        levels.append(sorted(new, key=repr))
    return levels if levels[-1] else levels[:-1]


def rank(rows, p=PRIME):
    """Rank of a sparse matrix given as dicts."""
    pivots, r = {}, 0
    for row in rows:
        row = {k: v % p for k, v in row.items() if v % p}
        while row:
            k = min(row)
            if k not in pivots:
                inv = pow(row[k], p - 2, p)
                pivots[k] = {a: b * inv % p for a, b in row.items()}
                r += 1
                break
            f = row[k]
            for a, b in pivots[k].items():
                v = (row.get(a, 0) - f * b) % p
                if v:
                    row[a] = v
                else:
                    row.pop(a, None)
    return r


def betti(poses, tracks, p=PRIME):
    """Betti numbers modulo the prime p, from the list of poses alone."""
    levels = cubes(poses, tracks)
    index = [{c: k for k, c in enumerate(level)} for level in levels]
    ranks = [0]
    for d in range(1, len(levels)):
        rows = []
        for c in levels[d]:
            row, sign = {}, 1
            for i, e in enumerate(c):
                if len(e) == 2:
                    for end, s in ((e[1], sign), (e[0], -sign)):
                        k = index[d - 1][c[:i] + ((end,),) + c[i + 1:]]
                        row[k] = row.get(k, 0) + s
                    sign = -sign
            rows.append(row)
        ranks.append(rank(rows, p))
    ranks.append(0)
    return [len(levels[d]) - ranks[d] - ranks[d + 1] for d in range(len(levels))]


def count_rules(poses, tracks):
    """Theorem 3: 1, 2 or 3 for 'at least three'.  Exact for at most three straight bars."""
    b = betti(poses, tracks) + [0]
    return 1 + min(b[1], 2)


# ---------------------------------------------------------------- a flag complex on the steps down

def descending(pose, heights, tracks, rules):
    """Steps that lower the height, and which of them can be made together."""
    steps = [(i, q) for i, t in enumerate(tracks) for q in t[pose[i]]
             if heights[i][q] < heights[i][pose[i]] and legal_step(pose, i, q, rules)]
    ok = {frozenset((s, t)) for s, t in combinations(steps, 2)
          if s[0] != t[0] and legal_step(pose[:s[0]] + (s[1],) + pose[s[0] + 1:], t[0], t[1], rules)}
    return steps, ok


def flag_top(vertices, joined, p=PRIME):
    """Largest k with nonzero reduced homology of the clique complex; None if there is none."""
    levels = [[()], [(v,) for v in sorted(vertices)]]
    while levels[-1]:
        levels.append([c + (v,) for c in levels[-1] for v in sorted(vertices)
                       if v > c[-1] and all(frozenset((u, v)) in joined for u in c)])
    levels.pop()
    index = [{c: k for k, c in enumerate(level)} for level in levels]
    ranks = [0]
    for d in range(1, len(levels)):
        ranks.append(rank([{index[d - 1][c[:i] + c[i + 1:]]: (-1) ** i for i in range(d)}
                           for c in levels[d]], p))
    ranks.append(0)
    holes = [d - 1 for d in range(len(levels)) if len(levels[d]) - ranks[d] - ranks[d + 1]]
    return max(holes) if holes else None


# ---------------------------------------------------------------- two bars, two studs, three rules

EXAMPLE = ([bar(5), bar(3)], {(0, 1): {p for p in product(range(5), range(3)) if p not in ((1, 1), (3, 1))}})
RED = ((0, 1), (4, 1))


def example_neighbours(p):
    tracks, rules = EXAMPLE
    return [p[:i] + (q,) + p[i + 1:] for i in (0, 1) for q in sorted(tracks[i][p[i]])
            if legal_step(p, i, q, rules)]


def tree_way(s, g):
    """The only way from s to g that never turns back and never enters a red pose."""
    before, queue = {s: None}, deque([s])
    while queue:
        p = queue.popleft()
        for q in example_neighbours(p):
            if q not in before and q not in RED:
                before[q] = p
                queue.append(q)
    way = [g]
    while way[-1] != s:
        way.append(before[way[-1]])
    return way[::-1]


def answer(s, g):
    """Number of the rule and the way it gives."""
    below = {r: (r[0], 0) for r in RED}
    if s in RED and g in RED:
        return 3, [s] if s == g else [s] + tree_way(below[s], below[g]) + [g]
    if s in RED:
        return 2, [s] + tree_way(below[s], g)
    if g in RED:
        return 2, tree_way(s, below[g]) + [g]
    return 1, tree_way(s, g)


def tighten(way):
    """Cancel steps against their reverse.  In a graph this gives the shortest way of the kind."""
    out = []
    for p in way:
        if len(out) >= 2 and out[-2] == p:
            out.pop()
        elif not out or out[-1] != p:
            out.append(p)
    return out


# ---------------------------------------------------------------- dials: every value occurs

def dials(p, q):
    """A bar with three places and max(p, q) dials.  The space is a p-torus and a q-torus joined by a segment."""
    n = max(p, q)
    tracks = [bar(3)] + [dial(4) for _ in range(n)]
    rules = {(0, k + 1): {(e, x) for e in range(3) for x in range(4)
                          if x == 0 or (e == 0 and k < p) or (e == 2 and k < q)} for k in range(n)}
    return tracks, rules, (0,) * (n + 1)


def bar_tori(d):
    """2d straight bars whose space is two d-tori joined by a segment."""
    tracks = [bar(7), bar(3)] + [bar(3)] * (2 * d - 2)
    bad = {(0, 1): {(1, 1), (5, 1), (3, 1), (3, 2)}}
    for k in range(1, d):
        bad[2 * k, 2 * k + 1] = {(1, 1)}
        for j in (2 * k, 2 * k + 1):
            bad[0, j] = {(3, 1), (3, 2)}
    rules = {(i, j): {x for x in product(tracks[i], tracks[j]) if x not in b} for (i, j), b in bad.items()}
    return tracks, rules, (0,) * (2 * d)


def product_of_questions(groups):
    """Is the product of all z(1)+z(2) nonzero, over two elements, for one-dimensional classes z?

    groups: one list per side of a wedge, entries are the truncation heights (2 for a circle, 4 for a rotation).
    Each class is used height-1 times.  Returns (number of factors, nonzero)."""
    gens = [(side, k) for side, g in enumerate(groups) for k in range(len(g))]
    high = {(side, k): groups[side][k] for side, k in gens}
    poly = {((), ()): 1}

    def times(mono, g):
        d = dict(mono)
        if any(h[0] != g[0] for h in d):
            return None
        d[g] = d.get(g, 0) + 1
        return None if d[g] >= high[g] else tuple(sorted(d.items()))

    count = 0
    for g in gens:
        for _ in range(high[g] - 1):
            count += 1
            new = {}
            for (a, b) in poly:
                for m in ((times(a, g), b), (a, times(b, g))):
                    if None not in m:
                        new[m] = new.get(m, 0) ^ 1
            poly = {m: 1 for m, v in new.items() if v}
    return count, bool(poly)


# ---------------------------------------------------------------- the head machine (hardness)

def head_machine(program, symbols, tape, start, halting, extra=0):
    """program: (state, symbol) -> (written, new state, +1 or -1).  Parts: head, one part per cell, 2*extra bars.

    The extra pairs of bars run in the maze with two studs, and only while the head stands in a halting state."""
    size = len(tape)
    states = {start} | {q for q, _ in program} | {v[1] for v in program.values()} | set(halting)
    head = {(j, q): set() for j in range(size) for q in states}
    for (q, a), (b, r, move) in program.items():
        for j in range(size):
            if 0 <= j + move < size:
                chain = [(j, q), (j, q, a, "read"), (j, q, a, "write"), (j, q, a, "done"), (j + move, r)]
                for x, y in zip(chain, chain[1:]):
                    head.setdefault(x, set()).add(y)
                    head.setdefault(y, set()).add(x)
    cell = {a: set() for a in symbols}
    for a in symbols:
        for b in symbols:
            if a != b:
                cell[a, b] = {a, b}
                cell[a].add((a, b))
                cell[b].add((a, b))
    rules = {}
    for j in range(size):
        ok = set()
        for h in head:
            allowed = set(symbols)
            if len(h) == 4 and h[0] == j:
                a, b = h[2], program[h[1], h[2]][0]
                allowed = {"read": {a}, "write": {a, b} if a == b else {a, (a, b), b}, "done": {b}}[h[3]]
            ok |= {(h, c) for c in allowed}
        rules[0, j + 1] = ok
    tracks = [head] + [cell] * size
    pose = ((0, start),) + tuple(tape)
    for k in range(extra):
        i = len(tracks)
        tracks += [bar(5), bar(3)]
        rules[i, i + 1] = EXAMPLE[1][0, 1]
        for x in (i, i + 1):
            rules[0, x] = {(h, y) for h in head for y in tracks[x]
                           if y == 0 or (len(h) == 2 and h[1] in halting)}
        pose += (0, 0)
    return tracks, rules, pose


# walks right over ones, turns every second 1 into 0, comes back at a blank and starts again; stops on "0" first
COUNTER = {("go", "0"): ("1", "back", -1), ("go", "1"): ("0", "go", 1),
           ("back", "0"): ("0", "back", -1), ("back", "1"): ("1", "back", -1), ("back", "L"): ("L", "go", 1)}


def counter(word, extra=0):
    """A binary counter between two end marks.  It stops when all digits have overflowed."""
    program = {k: v for k, v in COUNTER.items()}
    program["go", "L"] = ("L", "go", 1)
    program["go", "R"] = ("R", "full", -1)
    return head_machine(program, ("0", "1", "L", "R"), ("L",) + tuple(word) + ("R",), "go", {"full"}, extra)


def looper(word, extra=0):
    """Like the counter, but it wipes nothing and starts again after the overflow."""
    program = {k: v for k, v in COUNTER.items()}
    program["go", "L"] = ("L", "go", 1)
    program["go", "R"] = ("R", "back", -1)
    return head_machine(program, ("0", "1", "L", "R"), ("L",) + tuple(word) + ("R",), "go", {"full"}, extra)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--example", action="store_true")
    ap.add_argument("--dials", nargs=2, type=int, metavar=("P", "Q"))
    ap.add_argument("--machine", metavar="BITS")
    args = ap.parse_args()
    if args.dials:
        tracks, rules, pose = dials(*args.dials)
        X = piece(pose, tracks, rules)
        p, q = args.dials
        print(len(tracks), "parts,", len(X), "poses, Betti numbers", betti(X, tracks),
              "| factors and nonzero:", product_of_questions([[2] * p, [2] * q]))
    elif args.machine:
        for name, make in (("stops", counter), ("never stops", looper)):
            tracks, rules, pose = make(args.machine)
            X = piece(pose, tracks, rules)
            print(f"{name}: {len(X)} poses, rules needed {count_rules(X, tracks)}")
    else:
        tracks, rules = EXAMPLE
        X = piece((0, 0), tracks, rules)
        print(len(X), "poses, rules needed", count_rules(X, tracks))
        for s, g in (((1, 0), (1, 2)), ((0, 1), (4, 0)), ((0, 1), (4, 1))):
            n, way = answer(s, g)
            print(f"from {s} to {g}: rule {n}:", " ".join(f"{a}{b}" for a, b in way))


if __name__ == "__main__":
    main()
