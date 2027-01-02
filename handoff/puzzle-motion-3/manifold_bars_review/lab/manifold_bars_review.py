#!/usr/bin/env python3
"""Second reading of the note on bars whose positions form a closed surface.

Nothing here comes from lab/manifold_bars.py.  A machine is a list of tracks and a list of rules.  A track is
('bar', n) with positions 0..n-1 in a row or ('wheel', n) with n positions in a circle.  A rule is a triple
(i, j, allowed) with a function allowed(x_i, x_j).  The space is the union of all cells whose corners are legal.

    python -B lab/manifold_bars_review.py --genus 2      five bars, rules 1 to 4 of the note
    python -B lab/manifold_bars_review.py --wheels 2     two wheels and one bar, the same genus
    python -B lab/manifold_bars_review.py --dodecahedron Betti numbers from components alone
    python -B lab/manifold_bars_review.py --one-sided    three bars with a Moebius band, eight with a closed surface
"""
import argparse
from itertools import combinations, product


# ------------------------------------------------------------------ machines

def five_bars(g):
    """Bars a, b, c, d, e = 0..4 and the four rules, written down as rules."""
    h = g - 1
    C = {4 * k for k in range((h + 1) // 2)} if h % 2 else {4 * k + 2 for k in range(h // 2)}
    m = max(C) + 2
    close = {x for x in range(m + 1) if min(abs(x - c) for c in C) <= 1}
    tracks = [('bar', 3), ('bar', 3), ('bar', m + 1), ('bar', 3), ('bar', 3)]
    rules = [(0, 2, lambda a, c: a != 1 or c in (0, m)),
             (1, 3, lambda b, d: not b == d == 1),
             (1, 2, lambda b, c: b != 0 or c not in C),
             (1, 4, lambda b, e: e != 1 or b <= 1),
             (2, 4, lambda c, e: e != 1 or c in close)]
    return tracks, rules


def two_wheels_one_bar(g):
    """Wheel c with 4(g-1) positions, wheel b with four, one bar e with three.  One wheel meets the other at
    g-1 places, and e may pass its middle only when both wheels stand next to such a place."""
    h = g - 1
    tracks = [('wheel', 4 * h), ('wheel', 4), ('bar', 3)]
    rules = [(0, 1, lambda c, b: not (c % 4 == 0 and b == 0)),
             (0, 2, lambda c, e: e != 1 or c % 4 != 2),
             (1, 2, lambda b, e: e != 1 or b != 2)]
    return tracks, rules


def one_wheel_three_bars(g):
    """Wheel c with 4(g-1) positions in place of the first ring of five_bars, then bars b, d, e with three."""
    h = g - 1
    tracks = [('wheel', 4 * h), ('bar', 3), ('bar', 3), ('bar', 3)]
    rules = [(0, 1, lambda c, b: not (c % 4 == 0 and b == 0)),
             (1, 2, lambda b, d: not b == d == 1),
             (0, 3, lambda c, e: e != 1 or c % 4 != 2),
             (1, 3, lambda b, e: e != 1 or b <= 1)]
    return tracks, rules


def studs(*names):
    """Rules from stud names such as a0b2: bar a at 0 and bar b at 2 may not happen together."""
    return [(ord(n[0]) - 97, ord(n[2]) - 97, lambda x, y, n=n: (x, y) != (int(n[1]), int(n[3]))) for n in names]


def moebius_band():
    """Three bars and five studs."""
    return [('bar', 4), ('bar', 4), ('bar', 3)], studs('a0b0', 'a1b2', 'a3b3', 'a2c0', 'b1c2')


def mirrored(tracks, rules, boxes):
    """One three-position bar for each box.  It may be halfway only while the other parts are in the box."""
    n = len(tracks)
    out = list(rules)
    for t, box in enumerate(boxes):
        out += [(i, n + t, lambda x, e, ok=ok: e != 1 or x in ok) for i, ok in enumerate(box)]
    return tracks + [('bar', 3)] * len(boxes), out


def one_sided_surface():
    """A Moebius band on four bars, and four more bars that close it along four pieces of its rim."""
    band = studs('a0b2', 'a2c2', 'a0d2', 'b1c1', 'b0d0', 'b1d2', 'b2d2', 'c0d0', 'c0d2', 'c2d2')
    boxes = [((0, 1), (1, 2), (0, 1), (1,)), ((1,), (0, 1, 2), (1, 2), (1, 2)),
             ((0, 1, 2), (0, 1, 2), (1, 2), (0, 2)), ((0, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2))]
    return [('bar', 3)] * 4, band, boxes


# ------------------------------------------------------------------ the space, by flooding

def step(tracks, p, i, d):
    kind, n = tracks[i]
    x = p[i] + d
    if kind == 'wheel':
        x %= n
    elif not 0 <= x < n:
        return None
    return p[:i] + (x,) + p[i + 1:]


def legal_poses(tracks, rules):
    return {p for p in product(*(range(n) for _, n in tracks)) if all(f(p[i], p[j]) for i, j, f in rules)}


def pieces(tracks, P):
    left, out = set(P), []
    while left:
        todo = [left.pop()]
        piece = set(todo)
        while todo:
            p = todo.pop()
            for i in range(len(tracks)):
                for d in (1, -1):
                    q = step(tracks, p, i, d)
                    if q in left:
                        left.remove(q)
                        piece.add(q)
                        todo.append(q)
        out.append(piece)
    return out


def cells(tracks, P, k):
    """Cells of dimension k: {corner: directions}, each once, named by the lowest corner along every direction."""
    out = []
    for p in P:
        for dirs in combinations(range(len(tracks)), k):
            corners = [p]
            for i in dirs:
                corners += [step(tracks, q, i, 1) for q in corners if q is not None]
            if all(q in P for q in corners):
                out.append((p, dirs))
    return out


def surface_report(tracks, P):
    """For a connected pose set: (Euler characteristic, orientable) when every link is one circle, else None.

    The circle around a pose is walked step by step.  Orientation: every square is turned with a sign, and the
    signs are spread over common edges."""
    assert len(pieces(tracks, P)) == 1
    n = len(tracks)
    for p in P:
        out = [(i, d) for i in range(n) for d in (1, -1) if step(tracks, p, i, d) in P]
        joined = {s: [t for t in out if t[0] != s[0]
                      and step(tracks, step(tracks, p, *s), *t) in P] for s in out}
        if not out or any(len(v) != 2 for v in joined.values()):
            return None
        walk, last = [out[0]], None
        while True:
            a, b = joined[walk[-1]]
            nxt = a if a != last else b
            last = walk[-1]
            if nxt == walk[0]:
                break
            walk.append(nxt)
        if len(walk) != len(out) or len(walk) < 4:
            return None
    V, E, F = len(P), len(cells(tracks, P, 1)), cells(tracks, P, 2)
    sides = {}
    for k, (p, (i, j)) in enumerate(F):
        for e, s in (((p, i), 1), ((step(tracks, p, i, 1), j), 1), ((step(tracks, p, j, 1), i), -1), ((p, j), -1)):
            sides.setdefault(e, []).append((k, s))
    assert len(sides) == E and all(len(x) == 2 for x in sides.values())
    near = {k: [] for k in range(len(F))}
    for (k, s), (l, t) in sides.values():
        near[k].append((l, -s * t))
        near[l].append((k, -s * t))
    sign, todo, good = {0: 1}, [0], True
    while todo:
        k = todo.pop()
        for l, w in near[k]:
            if l not in sign:
                sign[l] = sign[k] * w
                todo.append(l)
            good &= sign[l] == sign[k] * w
    assert len(sign) == len(F)
    return V - E + len(F), good


def band_report(tracks, P):
    """For a surface with rim: (Euler characteristic, number of rim edges, orientable), or None."""
    assert len(pieces(tracks, P)) == 1
    n = len(tracks)
    for p in P:
        out = [(i, d) for i in range(n) for d in (1, -1) if step(tracks, p, i, d) in P]
        joined = {s: [t for t in out if t[0] != s[0]
                      and step(tracks, step(tracks, p, *s), *t) in P] for s in out}
        if not out or any(len(v) not in (1, 2) for v in joined.values()):
            return None
        seen, todo = {out[0]}, [out[0]]
        while todo:
            new = set(joined[todo.pop()]) - seen
            seen |= new
            todo += new
        if len(seen) != len(out):
            return None
    E, F = cells(tracks, P, 1), cells(tracks, P, 2)
    sides = {e: [] for e in E}
    for k, (p, (i, j)) in enumerate(F):
        for e, s in (((p, (i,)), 1), ((step(tracks, p, i, 1), (j,)), 1),
                     ((step(tracks, p, j, 1), (i,)), -1), ((p, (j,)), -1)):
            sides[e].append((k, s))
    near = {k: [] for k in range(len(F))}
    for x in sides.values():
        if len(x) == 2:
            (k, s), (l, t) = x
            near[k].append((l, -s * t))
            near[l].append((k, -s * t))
    sign, todo, good = {0: 1}, [0], True
    while todo:
        k = todo.pop()
        for l, w in near[k]:
            if l not in sign:
                sign[l] = sign[k] * w
                todo.append(l)
            good &= sign[l] == sign[k] * w
    assert len(sign) == len(F)
    return len(P) - len(E) + len(F), sum(len(x) == 1 for x in sides.values()), good


def rank2(columns):
    """Rank over the field with two elements, columns are integers read as bit sets."""
    pivot, r = {}, 0
    for c in columns:
        while c:
            k = c.bit_length()
            if k not in pivot:
                pivot[k] = c
                r += 1
                break
            c ^= pivot[k]
    return r


def betti2(tracks, P):
    """Betti numbers modulo two from the boundary matrices."""
    n = len(tracks)
    C = [cells(tracks, P, k) for k in range(n + 1)]
    ranks = [0]
    for k in range(1, n + 1):
        where = {c: a for a, c in enumerate(C[k - 1])}
        cols = []
        for p, dirs in C[k]:
            col = 0
            for i in dirs:
                rest = tuple(x for x in dirs if x != i)
                col ^= 1 << where[p, rest]
                col ^= 1 << where[step(tracks, p, i, 1), rest]
            cols.append(col)
        ranks.append(rank2(cols))
    ranks.append(0)
    return [len(C[k]) - ranks[k] - ranks[k + 1] for k in range(n + 1)]


# ------------------------------------------------------------------ plays

def left_over(tracks, rules, start, play):
    """Number of steps left when a closed play is unwound by exchanges and cancellations.  A play is a list of
    (part, +1 or -1).  Nothing is left exactly when the play can be shrunk."""
    def legal(q):
        return all(f(q[i], q[j]) for i, j, f in rules)

    def commute(a, b):
        if a[0] == b[0]:
            return False
        (i, x, _), (j, y, _) = sorted((a, b))
        ends = [(u % tracks[i][1], v % tracks[j][1]) for u in (x, x + 1) for v in (y, y + 1)]
        return all(f(u, v) for k, l, f in rules if (k, l) == (i, j) for u, v in ends)

    p, word = tuple(start), []
    assert legal(p)
    for i, d in play:
        q = step(tracks, p, i, d)
        assert q is not None and legal(q)
        gap = p[i] if d == 1 else q[i]
        k = len(word) - 1
        while k >= 0 and word[k] != (i, gap, -d) and commute(word[k], (i, gap, d)):
            k -= 1
        if k >= 0 and word[k] == (i, gap, -d):
            word.pop(k)
        else:
            word.append((i, gap, d))
        p = q
    assert p == tuple(start)
    return len(word)


# ------------------------------------------------------------------ twelve bars

def dodecahedron_faces():
    """Two faces touch when their normals, the twelve corners (0, +-1, +-t) and turns of an icosahedron, are at
    squared distance four.  Numbers a + bt are kept as pairs of integers, with t*t = t + 1."""
    pts = []
    for s in (1, -1):
        for t in (1, -1):
            v = [(0, 0), (s, 0), (0, t)]
            pts += [tuple(v[(k + r) % 3] for k in range(3)) for r in range(3)]

    def dist(p, q):
        a = b = 0
        for (x, y), (u, v) in zip(p, q):
            x, y = x - u, y - v
            a, b = a + x * x + y * y, b + 2 * x * y + y * y
        return a, b
    return [{j for j in range(12) if j != i and dist(pts[i], pts[j]) == (4, 0)} for i in range(12)]


def gap_sum(touch):
    """Sum over all nonempty sets of bars of (number of pieces of the set minus one)."""
    total = 0
    for J in range(1, 1 << len(touch)):
        left = {i for i in range(len(touch)) if J >> i & 1}
        count = 0
        while left:
            count += 1
            todo = [left.pop()]
            while todo:
                new = touch[todo.pop()] & left
                left -= new
                todo += new
        total += count - 1
    return total


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--genus', type=int)
    ap.add_argument('--wheels', type=int)
    ap.add_argument('--dodecahedron', action='store_true')
    ap.add_argument('--one-sided', action='store_true')
    a = ap.parse_args()
    for g, build in ((a.genus, five_bars), (a.wheels, two_wheels_one_bar)):
        if g:
            tracks, rules = build(g)
            P = legal_poses(tracks, rules)
            chi, good = surface_report(tracks, P)
            print(tracks)
            print(len(P), 'poses, every link one circle, Euler characteristic', chi, 'orientable' if good else 'not orientable',
                  ', genus', 1 - chi // 2)
    if a.one_sided:
        tracks, rules = moebius_band()
        P = legal_poses(tracks, rules)
        print('three bars:', len(P), 'poses, (Euler characteristic, rim edges, orientable)', band_report(tracks, P))
        tracks, rules = mirrored(*one_sided_surface())
        P = legal_poses(tracks, rules)
        print('eight bars:', len(P), 'poses, (Euler characteristic, orientable)', surface_report(tracks, P))
    if a.dodecahedron:
        print('first Betti number', gap_sum(dodecahedron_faces()))


if __name__ == '__main__':
    main()
