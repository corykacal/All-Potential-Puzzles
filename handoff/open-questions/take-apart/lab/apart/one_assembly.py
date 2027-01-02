#!/usr/bin/env python3
"""Checks for research/apart/one_assembly.md on small cases.

Parts are sets of unit cubes, given as tuples (x, y, z). A placement is one of the 24 turns of the
cube and a shift. The program tests

  lemma   the solid lemma on one axis
  twin    grooves on n parts: same collisions, and only the identity keeps the marks in the marks
  bumps   which assemblies survive when bumps are added and given arrangements must stay possible
  count   the boxes with exactly s assemblies of which r can be put together
  bars    boxes filled by equal bars

Run `python3 -B lab/apart/one_assembly.py` for all of them (about a minute), or name some.
"""
import itertools
import random
import sys
from collections import deque

UNITS = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


def add(u, v):
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2])


def sub(u, v):
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2])


def times(k, u):
    return (k * u[0], k * u[1], k * u[2])


def all_turns():
    out = []
    for p in itertools.permutations(range(3)):
        parity = sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3)) % 2
        for s in itertools.product((1, -1), repeat=3):
            if s[0] * s[1] * s[2] == (-1 if parity else 1):
                out.append((p, s))
    return out


TURNS = all_turns()
ONE = ((0, 1, 2), (1, 1, 1))


def turn(t, v):
    p, s = t
    return (s[0] * v[p[0]], s[1] * v[p[1]], s[2] * v[p[2]])


def put(t, shift, part):
    return frozenset(add(turn(t, v), shift) for v in part)


# --- the solid lemma on one axis

def check_lemma(top=14):
    for L in range(1, top):
        m = 3 * L + 2
        mid = set(range(L + 1, 2 * L + 1))
        assert mid == {m - 1 - r for r in mid}
        for t in range(m):
            assert any(y not in mid and y - t not in mid for y in range(t, m)), (L, t)
    # one value fewer at the rims is not enough
    bad = 0
    for L in range(1, top):
        c = L
        m = 2 * c + L
        mid = set(range(c, c + L))
        bad += any(all(y in mid or y - t in mid for y in range(t, m)) for t in range(m))
    print("lemma: holds for L <", top, "| with rims of width L it fails for", bad, "of", top - 1)


# --- random cuts

def connected(s):
    s = set(s)
    if not s:
        return False
    todo = [next(iter(s))]
    seen = set(todo)
    while todo:
        u = todo.pop()
        for d in UNITS:
            v = add(u, d)
            if v in s and v not in seen:
                seen.add(v)
                todo.append(v)
    return len(seen) == len(s)


def random_cut(shape, n, rng):
    shape = list(shape)
    seeds = rng.sample(shape, n)
    owner = {v: i for i, v in enumerate(seeds)}
    while len(owner) < len(shape):
        u = rng.choice(list(owner))
        v = add(u, rng.choice(UNITS))
        if v in shape and v not in owner:
            owner[v] = owner[u]
    return [frozenset(v for v in shape if owner[v] == i) for i in range(n)]


def box(a, b, c):
    return [(x, y, z) for x in range(a) for y in range(b) for z in range(c)]


# --- the twin with grooves

def groove(b, k):
    L = 2 * b + 5
    m = 3 * L + 2
    o = L + 1
    pts = [(o + x, o + 2) for x in range(2 * b + 3)] + [(o, o + 3), (o, o + 4)]
    pts += [(o + 2 * j + 2, o + (3 if k >> j & 1 else 1)) for j in range(b)]
    return m, [(x, y, m - 1) for x, y in pts]


def frame(m, t, c):
    """The placement that turns the big cube at the origin and puts it at the big place c."""
    _, s = t
    return t, tuple(m * c[i] + (0 if s[i] == 1 else m - 1) for i in range(3))


def refine(m, part):
    return {add(times(m, c), v) for c in part for v in itertools.product(range(m), repeat=3)}


def check_twin(tries=12, seed=1):
    rng = random.Random(seed)
    tested = 0
    for _ in range(tries):
        n = rng.choice((2, 3, 4, 7, 8))
        b = max(1, (n - 1).bit_length())
        parts = random_cut(box(*rng.choice(((2, 2, 2), (3, 2, 2), (3, 3, 1)))), n, rng)
        marks = []
        for i, p in enumerate(parts):
            c = rng.choice(sorted(p))
            m, g = groove(b, i)
            f = frame(m, rng.choice(TURNS), c)
            mark = put(*f, g)
            assert all(tuple(x // m for x in v) == c for v in mark)
            marks.append(mark)
        union = {v: k for k, mk in enumerate(marks) for v in mk}
        # the mark test, over all placements that send one small cube of the mark into the union
        for i, mk in enumerate(marks):
            good = []
            first = min(mk)
            for t in TURNS:
                for w in union:
                    s = sub(w, turn(t, first))
                    if all(add(turn(t, v), s) in union for v in mk):
                        good.append((t, s))
            assert good == [(ONE, (0, 0, 0))], good
        # collisions of two full parts and of the two carved parts in random placements
        fine = [refine(m, p) for p in parts[:2]]
        carved = [f - mk for f, mk in zip(fine, marks)]
        for _ in range(6):
            t = rng.choice(TURNS)
            s = tuple(rng.randrange(-2 * m, 2 * m) for _ in range(3))
            a = put(t, s, fine[0])
            full = not a.isdisjoint(fine[1])
            a = put(t, s, carved[0])
            assert full == (not a.isdisjoint(carved[1]))
            tested += 1
        assert all(connected(c) for c in carved)
    print("twin:", tries, "random cuts, only the identity passes the mark test;", tested,
          "random placements collide as before; the carved parts are connected")


# --- bumps that keep given arrangements

def assemblies(target, parts):
    """All placements of the parts that fill the target. Returns lists of (turn, shift)."""
    target = frozenset(target)
    out = []
    spots = []
    for p in parts:
        here = []
        first = min(p)
        for t in TURNS:
            for w in target:
                s = sub(w, turn(t, first))
                q = put(t, s, p)
                if q <= target:
                    here.append((q, (t, s)))
        spots.append(here)

    def go(i, left, chosen):
        if i == len(parts):
            out.append(tuple(chosen))
            return
        for q, g in spots[i]:
            if q <= left:
                go(i + 1, left - q, chosen + [g])
    go(0, target, [])
    return out


def inverse(t):
    for u in TURNS:
        if all(turn(u, turn(t, e)) == e for e in UNITS):
            return u


def relation(g, h):
    """How the part placed by g lies relative to the part placed by h."""
    u = inverse(h[0])
    s = turn(u, sub(g[1], h[1]))
    images = [turn(u, turn(g[0], e)) for e in UNITS]
    return tuple(images), s


def bump(m, N, number, c, d):
    """The bump on face `d` of the big cube `c`, with the given number."""
    L = 4 * N
    axis = next(i for i in range(3) if d[i])
    v = [0, 0, 0]
    v[axis] = m if d[axis] == 1 else -1
    v[(axis + 1) % 3] = L + 1 + number
    v[(axis + 2) % 3] = L + 1 + N + number
    return add(times(m, c), tuple(v))


def big(m, v):
    return tuple(x // m for x in v)


def bumped(parts, keep):
    """Bumps of every part, and for every part the small cubes that the kept arrangements remove.
    `keep` is a list of steps: (shifts before, set of moved parts, direction)."""
    faces = [(i, c, d) for i, p in enumerate(parts) for c in sorted(p) for d in UNITS
             if add(c, d) not in p]
    N = len(faces)
    m = 12 * N + 2
    bumps = [[] for _ in parts]
    for l, (i, c, d) in enumerate(faces):
        bumps[i].append(bump(m, N, l, c, d))
    gone = [set() for _ in parts]
    for start, group, d in keep:
        for k in range(m + 1 if group else 1):
            at = [add(times(m, start[i]), times(k, d) if i in group else (0, 0, 0))
                  for i in range(len(parts))]
            spots = {}
            for i, bs in enumerate(bumps):
                for b in bs:
                    w = add(b, at[i])
                    assert w not in spots, "two bumps meet"
                    spots[w] = i
                    for j, p in enumerate(parts):
                        if j != i:
                            v = sub(w, at[j])
                            if big(m, v) in p:
                                gone[j].add(v)
    L = 4 * N
    for g in gone:
        assert all(any(L < x % m <= 2 * L for x in v) for v in g)
    return m, bumps, gone


def survives(m, parts, bumps, gone, w):
    """Do the changed parts fit into the outline of the home arrangement when placed as w says?"""
    target = set().union(*parts)
    outline = {b for i, bs in enumerate(bumps) for b in bs if big(m, b) not in target}
    fine = [(t, tuple(m * s[i] + (0 if t[1][i] == 1 else m - 1) for i in range(3))) for t, s in w]
    owner = {}
    for j, (p, g) in enumerate(zip(parts, w)):
        for v in put(*g, p):
            owner[v] = j
    removed = [put(*g, r) for g, r in zip(fine, gone)]
    seen = set()
    for i, bs in enumerate(bumps):
        for b in put(*fine[i], bs):
            if b in seen:
                return False
            seen.add(b)
            c = big(m, b)
            if c not in target:
                if b not in outline:
                    return False
            elif b not in removed[owner[c]]:
                return False
    return True


def predicted(parts, keep, w):
    """The rule of Theorem 2."""
    target = set().union(*parts)
    n = len(parts)
    seen = set()
    for start, group, d in keep:
        for k in (0, 1):
            at = [(ONE, add(start[i], times(k, d) if i in group else (0, 0, 0))) for i in range(n)]
            seen |= {(i, j, relation(at[i], at[j])) for i in range(n) for j in range(n) if i != j}
    owner = {}
    for j, (p, g) in enumerate(zip(parts, w)):
        for v in put(*g, p):
            owner[v] = j
    for i, p in enumerate(parts):
        out_home = any(add(v, d) not in target for v in p for d in UNITS)
        out_now = any(add(v, d) not in target for v in put(*w[i], p) for d in UNITS)
        if (out_home or out_now) and w[i] != (ONE, (0, 0, 0)):
            return False
        for v in put(*w[i], p):
            for d in UNITS:
                j = owner.get(add(v, d), i)
                if j != i and (i, j, relation(w[i], w[j])) not in seen:
                    return False
    return True


def legal(parts, at):
    cubes = [add(v, s) for p, s in zip(parts, at) for v in p]
    return len(cubes) == len(set(cubes))


def random_plays(parts, rng, length):
    """A random walk of legal steps from home, and the home arrangement itself."""
    n = len(parts)
    at = [(0, 0, 0)] * n
    keep = [(tuple(at), frozenset(), (1, 0, 0))]
    for _ in range(length):
        group = frozenset(i for i in range(n) if rng.random() < 0.4)
        d = rng.choice(UNITS)
        new = [add(s, d) if i in group else s for i, s in enumerate(at)]
        if group and legal(parts, new):
            keep.append((tuple(at), group, d))
            at = new
    return keep


def check_bumps(tries=60, seed=2):
    rng = random.Random(seed)
    total = kept = alone = 0
    for k in range(tries):
        if k % 3 == 0:
            # two blocks hidden in a shell: they can trade places inside
            core = [(1, 1, z) for z in range(1, 4)]
            cut = [frozenset(core[:1]), frozenset(core[1:])]
            shell = [v for v in box(3, 3, 5) if v not in core]
            left = frozenset(v for v in shell if v[0] == 0)
            parts = cut + [left, frozenset(v for v in shell if v[0] > 0)]
            keep = random_plays(parts, rng, 15)
            if k % 2:
                # keep also the arrangement in which the two hidden blocks have traded places
                keep.append((((0, 0, 2), (0, 0, -1), (0, 0, 0), (0, 0, 0)), frozenset(), (1, 0, 0)))
        else:
            n = rng.choice((2, 3, 4))
            parts = random_cut(box(*rng.choice(((2, 2, 2), (3, 2, 2), (4, 2, 1)))), n, rng)
            keep = random_plays(parts, rng, 15)
        m, bumps, gone = bumped(parts, keep)
        alive = 0
        for w in assemblies(set().union(*parts), parts):
            a = survives(m, parts, bumps, gone, w)
            assert a == predicted(parts, keep, w), (parts, w)
            total += 1
            alive += a
        assert alive >= 1
        kept += alive
        alone += alive == 1
    print("bumps:", tries, "puzzles with", total, "assemblies on paper,", kept, "survive, and",
          alone, "puzzles have exactly one left; the rule of Theorem 2 agrees every time")


# --- exactly s assemblies, r of them possible

def tunnel(r, s):
    """The tunnel as a chain of cubes, and the box around it."""
    if r == 0:
        chain = [(2 + x, 1, 1) for x in range(s + 1)]
        return chain, (s + 4, 3, 3)
    t = s - r
    down = [(1, 1, r + 1 - k) for k in range(r + 1)]
    level = [(1 + x, 1, 1) for x in range(1, t + 1)]
    return down + level, (t + 3, 3, r + 2)


def can_leave(block, domino, far):
    """Can the domino slide away from the block when nothing else is there?"""
    seen = {(0, 0, 0)}
    todo = deque(seen)
    while todo:
        s = todo.popleft()
        if max(map(abs, s)) > far:
            return True
        for d in UNITS:
            t = add(s, d)
            if t not in seen and all(add(v, t) not in block for v in domino):
                seen.add(t)
                todo.append(t)
    return False


def takes_apart(parts, far):
    """Take single parts away one at a time, as long as something moves. A part that got away is no
    longer in the way, and taking apart has no dead ends, so the order does not matter."""
    left = list(parts)
    going = True
    while going and len(left) > 1:
        going = False
        for p in left[1:]:
            rest = set().union(*(q for q in left if q is not p))
            if can_leave(rest, p, far):
                left.remove(p)
                going = True
                break
    return len(left) == 1


def check_count(top=4):
    for s in range(1, top + 1):
        for r in range(s + 1):
            chain, size = tunnel(r, s)
            whole = frozenset(box(*size))
            block = whole - set(chain)
            pictures = set()
            symmetries = []
            for t in TURNS:
                q = put(t, (0, 0, 0), whole)
                low = tuple(min(v[i] for v in q) for i in range(3))
                g = (t, times(-1, low))
                if put(*g, whole) == whole:
                    symmetries.append(g)
            # the block reaches all faces of the box, so it can only be placed by these
            assert all(any(v[i] == e for v in block) for i in range(3) for e in (0, size[i] - 1))
            for g in symmetries:
                hole = whole - put(*g, block)
                for u in hole:
                    for d in UNITS[::2]:
                        v = add(u, d)
                        if v in hole:
                            pictures.add((frozenset(put(*g, block)), frozenset((u, v))))
            classes = {min(tuple(sorted((tuple(sorted(put(*g, b))), tuple(sorted(put(*g, d))))))
                           for g in symmetries) for b, d in pictures}
            assert len(classes) == s, (s, r, len(classes))
            good = 0
            for k in range(s):
                d = frozenset(chain[k:k + 2])
                parts = [block, d] + [frozenset([v]) for v in chain if v not in d]
                ok = takes_apart(parts, max(size) + 2)
                assert ok == (k < r)
                good += ok
            assert good == r
    print("count: every pair r <= s <= %d has exactly s assemblies, and exactly r come apart" % top)


def check_bars():
    for a, c, k in ((1, 1, 3), (2, 2, 3), (3, 2, 4), (3, 3, 4), (2, 2, 2), (3, 1, 3)):
        target = frozenset(box(a, c, k))

        def count(left):
            if not left:
                return 1
            u = min(left)
            n = 0
            for d in UNITS[::2]:
                bar = frozenset(add(u, times(i, d)) for i in range(k))
                if bar <= left:
                    n += count(left - bar)
            return n
        n = count(target)
        assert (n == 1) == (k > max(a, c) or (a == 1 or c == 1) and k > min(a, c) and k != max(a, c))
    print("bars: a box a by c by k with k > a, c is filled by equal bars of length k in one way")


CHECKS = dict(lemma=check_lemma, twin=check_twin, bumps=check_bumps, count=check_count,
              bars=check_bars)

if __name__ == "__main__":
    for name in sys.argv[1:] or CHECKS:
        CHECKS[name]()
