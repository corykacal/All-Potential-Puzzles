"""The three-room board written again from its drawing, without the program of the note.

A token stands on a 5 by 5 board. At home the three rooms are closed. A page can be turned only on its
outline and takes two steps. The poses are found by playing from one corner. Then the program counts the
steps and the legal squares, checks that the space is a closed surface, computes its homology over the
integers and over the fields with 2 and 3 elements, lists the poses of its double cover, and looks for an
explicit recipe that shrinks two laps. Standard library only.

    python -B lab/three_rooms_check.py
"""
from collections import deque
from itertools import combinations, product

HOME = """
. . . . .
. C . . .
. . . . .
. A . B .
. . . . .
"""
PAGES = ["""
_ _ _ _ _
_ _ _ _ _
o o o o o
o A . B o
o o o o o
""", """
o o o _ _
o C o _ _
o . o _ _
o A o _ _
o o o _ _
""", """
o o o o o
o C . . o
o o o . o
_ _ o B o
_ _ o o o
"""]


def read(text):
    rows = [line.split() for line in text.split("\n") if line.strip()]
    return {(x, len(rows) - 1 - y): mark for y, row in enumerate(rows) for x, mark in enumerate(row)}


def legal(pose, home, pages):
    """The one rule between the token and the page slider."""
    (x, arm, height) = pose
    if height == 0:
        return arm == 0 and home.get(x) == "."
    mark = pages[arm - 1].get(x, "_")
    return mark == "o" if height == 1 else mark != "_"


def slider_steps(arm, height):
    if height == 0:
        return [(a, 1) for a in (1, 2, 3)]
    return [(0, 0) if height == 1 else (arm, 1)] + ([(arm, 2)] if height == 1 else [])


def moves(pose, home, pages):
    (x, y), arm, height = pose
    near = [((x + a, y + b), arm, height) for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1))]
    near += [((x, y), a, h) for a, h in slider_steps(arm, height)]
    return [q for q in near if legal(q, home, pages)]


def flood(start, home, pages):
    seen, queue = {start}, deque([start])
    while queue:
        for q in moves(queue.popleft(), home, pages):
            if q not in seen:
                seen.add(q)
                queue.append(q)
    return seen


def squares_of(near):
    """Unit squares: two different ways p-a-q and p-b-q where the steps a and b are in different
    directions. Found from the steps alone: opposite sides must be parallel."""
    def kind(p, q):
        if p[0] == q[0]:
            return ("slider", frozenset((p[1:], q[1:])))
        return ("x" if p[0][1] == q[0][1] else "y", frozenset((p[0], q[0])))
    def parallel(p, q, r, s):
        a, b = kind(p, q), kind(r, s)
        if a[0] != b[0]:
            return False
        if a[0] == "slider":
            return a[1] == b[1]
        move = lambda u, v: abs(u[0][0] - v[0][0]) + abs(u[0][1] - v[0][1])
        return move(p, q) == move(r, s) == 1
    found = {}
    for p in near:
        for a, b in combinations(sorted(near[p]), 2):
            if kind(p, a)[0] == kind(p, b)[0]:
                continue
            for q in near[a] & near[b] - {p}:
                if parallel(p, a, b, q) and parallel(p, b, a, q) and q[0] != a[0] or (
                        q != p and parallel(p, a, b, q) and parallel(p, b, a, q)):
                    found[frozenset((p, a, b, q))] = (p, a, q, b)
    return list(found.values())


def rank(rows, p):
    """Rank over the field with p elements of a list of sparse rows."""
    pivots = {}
    for row in rows:
        row = {k: v % p for k, v in row.items() if v % p}
        while row:
            k = min(row)
            if k not in pivots:
                scale = pow(row[k], -1, p)
                pivots[k] = {c: v * scale % p for c, v in row.items()}
                break
            f = row[k]
            for c, v in pivots[k].items():
                v = (row.get(c, 0) - f * v) % p
                if v:
                    row[c] = v
                else:
                    row.pop(c, None)
    return len(pivots)


def smith(rows):
    """Diagonal entries of the normal form over the integers, for sparse rows."""
    rows = [dict(r) for r in rows if r]
    out = []
    while rows:
        i, k = min(((i, k) for i, r in enumerate(rows) for k in r), key=lambda t: abs(rows[t[0]][t[1]]))
        pivot = rows[i]
        d = pivot[k]
        dirty = False
        for j, r in enumerate(rows):
            if j != i and k in r:
                q = r[k] // d
                for c, v in pivot.items():
                    w = r.get(c, 0) - q * v
                    if w:
                        r[c] = w
                    else:
                        r.pop(c, None)
                dirty |= k in r
        if dirty:
            continue
        others = [c for c in pivot if c != k and pivot[c] % d]
        if others:
            c = others[0]
            q = pivot[c] // d                       # subtract q times column k from column c
            for r in rows:
                if k in r:
                    w = r.get(c, 0) - q * r[k]
                    if w:
                        r[c] = w
                    else:
                        r.pop(c, None)
            continue
        out.append(abs(d))
        rows.pop(i)
        rows = [r for r in rows if r]
    return sorted(out)


def boundaries(near, squares):
    points = {p: n for n, p in enumerate(sorted(near))}
    steps = {}
    for p in sorted(near):
        for q in sorted(near[p]):
            if p < q:
                steps[p, q] = len(steps)
    first = [{points[q]: 1, points[p]: -1} for p, q in steps]
    second = []
    for s in squares:
        row = {}
        for p, q in zip(s, s[1:] + s[:1]):
            e, sign = ((p, q), 1) if p < q else ((q, p), -1)
            row[steps[e]] = row.get(steps[e], 0) + sign
        second.append(row)
    return steps, first, second


def surface(near, squares):
    """Is every step a side of exactly two squares and do the squares around each pose form one ring?"""
    sides, corner = {}, {p: {} for p in near}
    for s in squares:
        for k in range(4):
            a, p, b = s[k - 1], s[k], s[(k + 1) % 4]
            sides[frozenset((p, b))] = sides.get(frozenset((p, b)), 0) + 1
            corner[p].setdefault(a, []).append(b)
            corner[p].setdefault(b, []).append(a)
    for p, ring in corner.items():
        if set(ring) != near[p] or any(len(v) != 2 for v in ring.values()):
            return False
        start = min(ring)
        last, here, size = None, start, 0
        while True:
            a, b = ring[here]
            last, here = here, (b if a == last else a)
            size += 1
            if here == start:
                break
        if size != len(ring):
            return False
    return set(sides.values()) == {2}


def double_cover(near, squares):
    """Find signs on the steps with product one around every square, by elimination over two elements.
    Returns the lift of the poses, or None when all such signs are trivial."""
    steps, first, second = boundaries(near, squares)
    number = len(steps)
    pivots = {}
    for row in second:
        bits = 0
        for c, v in row.items():
            if v % 2:
                bits |= 1 << c
        while bits:
            low = bits & -bits
            if low not in pivots:
                pivots[low] = bits
                break
            bits ^= pivots[low]
    tree, seen = set(), {min(near)}
    queue = deque(seen)
    while queue:
        p = queue.popleft()
        for q in sorted(near[p]):
            if q not in seen:
                seen.add(q)
                queue.append(q)
                tree.add((min(p, q), max(p, q)))
    for e in tree:                                 # signs are one on a spanning tree
        bits = 1 << steps[e]
        while bits:
            low = bits & -bits
            if low not in pivots:
                pivots[low] = bits
                break
            bits ^= pivots[low]
    free = [k for k in range(number) if (1 << k) not in pivots]
    if not free:
        return None
    value = {free[0]: 1}
    for k in free[1:]:
        value[k] = 0
    for low in sorted(pivots, reverse=True):
        rest, total = pivots[low] ^ low, 0
        while rest:
            b = rest & -rest
            total ^= value[b.bit_length() - 1]
            rest ^= b
        value[low.bit_length() - 1] = total
    sign = {e: value[n] for e, n in steps.items()}
    lift = {(p, s): set() for p in near for s in (0, 1)}
    for (p, q), v in sign.items():
        for s in (0, 1):
            lift[p, s].add((q, s ^ v))
            lift[q, s ^ v].add((p, s))
    up = []
    for s in squares:
        for level in (0, 1):
            here, path = level, []
            for p, q in zip(s, s[1:] + s[:1]):
                path.append((p, here))
                here ^= sign[min(p, q), max(p, q)]
            assert here == level
            up.append(tuple(path))
    return sign, lift, up


def lap(center, home):
    x, y = center
    ring = [(1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1), (1, 0), (1, 1)]
    walk = [((x + a, y + b), 0, 0) for a, b in ring]
    assert all(home.get(p[0]) == "." for p in walk)
    return walk


def components(near):
    left, count = set(near), 0
    while left:
        count += 1
        stack = [left.pop()]
        while stack:
            for q in near[stack.pop()] & left:
                left.discard(q)
                stack.append(q)
    return count


def report(home_text=HOME, page_texts=PAGES):
    home, pages = read(home_text), [read(t) for t in page_texts]
    board = sorted(home)
    everything = {(x, a, h) for x in board for a, h in [(0, 0)] + [(a, h) for a in (1, 2, 3) for h in (1, 2)]
                  if legal((x, a, h), home, pages)}
    poses = flood(((0, 0), 0, 0), home, pages)
    near = {p: set(moves(p, home, pages)) for p in poses}
    squares = squares_of(near)
    steps, first, second = boundaries(near, squares)
    out = {"poses": len(poses), "missed": len(everything - poses), "steps": len(steps),
           "squares": len(squares), "surface": surface(near, squares)}
    r1 = {p: rank(first, p) for p in (2, 3)}
    r2 = {p: rank(second, p) for p in (2, 3)}
    for p in (2, 3):
        out[f"betti mod {p}"] = (len(poses) - r1[p], len(steps) - r1[p] - r2[p], len(squares) - r2[p])
    d = smith(second)
    out["H1"] = (len(steps) - r1[3] - len(d), [v for v in d if v > 1])
    out["H2"] = len(squares) - len(d)
    cover = double_cover(near, squares)
    if cover:
        sign, lift, up = cover
        out["cover"] = (len(lift), components(lift), surface(lift, up))
        s2, f2, b2 = boundaries(lift, up)
        out["cover Euler"] = len(lift) - len(s2) + len(up)
        d2 = smith(b2)
        out["cover H1"] = (len(s2) - rank(f2, 3) - len(d2), [v for v in d2 if v > 1])
        rooms = {m: x for x, m in home.items() if m not in "._"}
        out["laps"] = {m: sum(sign[min(p, q), max(p, q)] for p, q in zip(w, w[1:])) % 2
                       for m, x in rooms.items() for w in [lap(x, home)]}
    return out, near, squares, home


if __name__ == "__main__":
    out, near, squares, home = report()
    for k, v in out.items():
        print(k, v)
