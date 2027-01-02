"""Independent checks for the second reading of planar_part, written from the text of the note alone.

* The three-room board: the poses found by playing, homology over the integers, the double cover, and an
  explicit recipe that shrinks two laps and uses each of the 112 legal squares once.
* The cases of the fiber lemma for the slider on the Y, two bars, three bars and the tilting stool.
* Plans built from the words of the proof of the main theorem, compared with the presentation.
* The plate and the stool as true solids in exact fractions, with true rotations.

Standard library only.    python -B lab/planar_part_review.py
"""
import random
from collections import deque
from fractions import Fraction
from itertools import combinations, permutations, product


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
    """All unit squares with legal corners: two board steps, or a board step and a slider step."""
    found = []
    for p in near:
        (x, y), c = p[0], p[1:]
        sides = [q for q in near[p] if q[1:] == c and q[0] > p[0]]
        turns = [q for q in near[p] if q[0] == p[0] and q[1:] > c]
        for a, b in [(a, b) for a, b in combinations(sides, 2)] + [(a, b) for a in sides for b in turns]:
            far = (b[0][0] + a[0][0] - x, b[0][1] + a[0][1] - y)
            q = (far,) + b[1:]
            if q in near and q in near[a] and q in near[b]:
                found.append((p, a, q, b))
    return found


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


def shrink_twice(near, squares, walk):
    """Shrink a closed walk run twice. Returns the changes (old side of a square, new side, rest of walk)."""
    sign, lift, up = double_cover(near, squares)
    loop, level = [], 0
    for p, q in list(zip(walk, walk[1:])) * 2:
        loop.append((p, level))
        level ^= sign[min(p, q), max(p, q)]
    assert level == 0 and len(set(loop)) == len(loop)
    owner = {}
    for n, s in enumerate(up):
        for a, b in zip(s, s[1:] + s[:1]):
            owner.setdefault(frozenset((a, b)), []).append(n)
    wall = {frozenset(e) for e in zip(loop, loop[1:] + loop[:1])}
    first = owner[frozenset(loop[:2])][0]
    inside, stack = {first}, [first]
    while stack:
        s = up[stack.pop()]
        for e in map(frozenset, zip(s, s[1:] + s[:1])):
            for n in owner[e] if e not in wall else ():
                if n not in inside:
                    inside.add(n)
                    stack.append(n)
    recipe, down = [], lambda path: [p for p, _ in path]
    while inside:
        size = len(loop)
        place = {p: k for k, p in enumerate(loop)}
        for k in range(size):
            n = next((n for n in owner[frozenset((loop[k], loop[(k + 1) % size]))] if n in inside), None)
            if n is None:
                continue
            corners = [place[p] for p in up[n] if p in place]
            start = k
            while loop[(start - 1) % size] in up[n] and k - start < 3:
                start -= 1
            arc = [loop[(start + j) % size] for j in range(len(corners))]
            if set(arc) == {loop[c] for c in corners} and (len(arc) < 4 or size >= 4):
                break
        else:
            raise AssertionError("no free square")
        rest = [loop[(start + len(arc) + j) % size] for j in range(size - len(arc))]
        s = list(up[n])
        s = s[s.index(arc[0]):] + s[:s.index(arc[0])]
        if len(arc) > 1 and s[1] != arc[1]:
            s = s[:1] + s[:0:-1]
        other = [arc[0]] + s[:len(arc) - 1:-1] + ([arc[-1]] if len(arc) > 1 else [])
        recipe.append((down(arc), down(other), down(rest)))
        inside.discard(n)
        loop = other + rest
        if size == 4:
            break
    assert not inside
    return recipe


def replay(walk, recipe, squares):
    """Check a recipe step by step on the board itself. Returns the legal squares in the order of use."""
    legal_squares, used = {frozenset(s): s for s in squares}, []
    now = [p for p in walk[:-1]] * 2
    for old, new, rest in recipe:
        full = old + rest
        assert len(full) == len(now) and any(now[k:] + now[:k] == full for k in range(len(now)))
        s = legal_squares[frozenset(old) | frozenset(new)]
        ring = old + new[-2:0:-1]
        assert len(ring) == 4 and all(frozenset(e) in {frozenset(f) for f in zip(s, s[1:] + s[:1])}
                                      for e in zip(ring, ring[1:] + ring[:1]))
        used.append(frozenset(s))
        now = new + rest
    return used, now


# ---------------------------------------------------------------- the cases of the fiber lemma

def grid_controller(points):
    """Settings on a grid. Unit cells with all corners allowed are filled."""
    def cells(legal):
        n, out = len(next(iter(points))), set()
        for v in legal:
            for d in range(n + 1):
                for moving in combinations(range(n), d):
                    corners = [tuple(x + (i in on) for i, x in enumerate(v))
                               for r in range(d + 1) for on in combinations(moving, r)]
                    if all(c in legal for c in corners):
                        out.add(frozenset(corners))
        return out
    return cells


def tree_controller(edges):
    def cells(legal):
        return {frozenset((v,)) for v in legal} | {frozenset(e) for e in edges if set(e) <= legal}
    return cells


def controllers():
    """name -> (demand of each setting, filled cells, home, turned pages)."""
    F, I, O = "F", lambda a: f"in{a}", lambda a: f"on{a}"
    out = {}
    need = {"h": {F}}
    for a in (1, 2, 3):
        need[a, 1], need[a, 2] = {O(a)}, {I(a)}
    edges = [e for a in (1, 2, 3) for e in (("h", (a, 1)), ((a, 1), (a, 2)))]
    out["Y"] = need, tree_controller(edges), "h", [(a, 2) for a in (1, 2, 3)]
    s = {-2: {I(2)}, -1: {O(2)}, 0: {F}, 1: set(), 2: {O(1)}, 3: {I(1)}}
    t = {0: {F}, 1: set(), 2: {O(3)}, 3: {I(3)}}
    maze = ["..##..", "..#...", "#.#..#", "######"]
    need = {(i - 2, 3 - r): s[i - 2] | t[3 - r] for r, row in enumerate(maze) for i, c in enumerate(row) if c == "#"}
    out["two bars"] = need, grid_controller(need), (0, 0), [(3, 1), (-2, 1), (1, 3)]
    s = {-2: {O(2)}, -1: {I(2)}, 0: set(), 1: {I(1)}, 2: {O(1)}}
    t, u = {0: {F}, 1: {F}, 2: set()}, {0: set(), 1: set(), 2: {I(3)}, 3: {O(3)}}
    need = {(a, b, c): s[a] | t[b] | u[c] for a, b, c in product(s, t, u)
            if not (b == 1 and (a % 2 or c not in (0, 3)) or b == 2 and c == 1 or c == 0 == a or c > 1 and a)}
    out["three bars"] = need, grid_controller(need), (0, 0, 1), [(1, 2, 0), (-1, 2, 0), (0, 2, 2)]
    need, edges = {}, []
    for arm in STOOL:
        edges += list(zip(arm, arm[1:]))
        for a, b, c in arm:
            need[a, b, c] = s[a] | {0: {F}, 1: set()}[b] | {0: set(), 1: {I(3)}, 2: {O(3)}}[c]
    out["stool"] = need, tree_controller(edges), (0, 0, 0), [arm[-1] for arm in STOOL]
    return out


def fiber_cases(need, cells, home, ends):
    """Check the three conditions of the fiber lemma in all 35 cases. Returns the number of cases."""
    count = 0
    for hall, state in product((True, False), product(("out", "in", "on"), repeat=3)):
        if not hall and "on" in state:
            continue
        count += 1
        true = {"F"} if hall else set()
        for a, s in enumerate(state, 1):
            true |= {f"in{a}"} if s != "out" else set()
            true |= {f"on{a}"} if s == "on" else set()
        legal = {c for c, n in need.items() if n <= true}
        assert (home in legal) == hall and [e in legal for e in ends] == [s != "out" for s in state]
        space, part = cells(legal), {v: v for v in legal}
        def find(v):
            while part[v] != v:
                v = part[v]
            return v
        for cell in space:
            v, *others = cell
            for w in others:
                part[find(w)] = find(v)
        marked = ([home] if hall else []) + [e for e, s in zip(ends, state) if s != "out"]
        assert {find(v) for v in legal} == {find(v) for v in marked}
        for (e, s), (f, r) in combinations(zip(ends, state), 2):
            if "out" not in (s, r) and find(e) == find(f):
                assert s == r == "on"
        if hall:
            assert all((find(e) == find(home)) == (s == "on") for e, s in zip(ends, state) if s != "out")
        while True:                                  # remove free faces as long as there are any
            pair = next(((f, up[0]) for f in space for up in [[g for g in space if f < g]] if len(up) == 1), None)
            if pair is None:
                break
            space -= set(pair)
        assert all(len(c) == 1 for c in space) and len(space) == len({find(v) for v in legal})
    return count


# ---------------------------------------------------------------- plans from the text of the proof

def rect(x0, y0, x1, y1):
    return {(x, y) for x in range(x0, x1) for y in range(y0, y1)}


def points(disc):
    return {(x + a, y + b) for x, y in disc for a in (0, 1) for b in (0, 1)}


def outline(disc):
    return {(x, y) for x, y in points(disc) if not {(x, y), (x - 1, y), (x, y - 1), (x - 1, y - 1)} <= disc}


def text_plan(s, words):
    """Rooms and pages as in the proof. Discs are sets of unit squares. Letters are numbered from one."""
    letters = sum(max(1, len(w)) for w in words)
    columns = 2 * letters + 2 if words else 1
    X, Y = (lambda k: 4 * k + 4), (lambda i: 4 * (s - i) + 2)
    bus = Y(1) + 3 if s else 1
    width, height = 4 * columns + 3, bus + 4
    assert width <= 8 * (sum(map(len, words)) + len(words)) + 11 and height == 4 * s + 5
    rooms = {(X(k), Y(i)) for i in range(1, s + 1) for k in range(columns)}
    pages = ([], [], [])
    for i in range(1, s + 1):
        for k in range(columns - 1):
            pages[k % 2].append(rect(X(k) - 1, Y(i) - 1, X(k + 1) + 1, Y(i) + 1))
    k = 0
    for w in words:
        disc, lanes = set(), []
        for c in w or [0]:
            k += 1
            lanes.append(X(2 * k) - 3)
            if c:
                room = X(2 * k) if c > 0 else X(2 * k - 1)
                disc |= rect(lanes[-1], Y(abs(c)) - 1, lanes[-1] + 2, bus + 2)
                disc |= rect(room - 1, Y(abs(c)) - 1, room + 1, Y(abs(c)) + 1)
        pages[2].append(disc | rect(lanes[0], bus, lanes[-1] + 2, bus + 2))
    return width, height, rooms, pages


def check_plan(width, height, rooms, pages):
    """Rooms, distances, simple outlines, and that the grid sees discs and outlines correctly."""
    around = [(a, b) for a in (-1, 0, 1) for b in (-1, 0, 1)]
    for x, y in rooms:
        assert 0 < x < width - 1 and 0 < y < height - 1
        assert not any((x + a, y + b) in rooms for a, b in around if a or b)
    for family in pages:
        used = {}
        for n, disc in enumerate(family):
            area, rim = points(disc), outline(disc)
            assert all(0 <= x < width and 0 <= y < height for x, y in area) and not rim & rooms
            assert all(used.get((x + a, y + b), n) == n for x, y in area for a, b in around)
            used.update((p, n) for p in area)
            full = {(x, y) for x, y in area if {(x + 1, y), (x, y + 1), (x + 1, y + 1)} <= area}
            assert full == disc
            assert not any({(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)} <= rim for x, y in full)
            near, edges = {p: set() for p in rim}, 0
            for x, y in area:
                for q, other in (((x + 1, y), (x, y - 1)), ((x, y + 1), (x - 1, y))):
                    if q in area:
                        edges += 1
                        on_rim = ((x, y) in disc) != (other in disc)
                        assert on_rim == ((x, y) in rim and q in rim)
                        if on_rim:
                            near[x, y].add(q)
                            near[q].add((x, y))
            assert len(area) - edges + len(disc) == 1 and all(len(v) == 2 for v in near.values())
            assert components(near) == 1


def plan_space(width, height, rooms, pages):
    """Steps and squares of the machine with the slider on the Y, in the form used above."""
    board = set(product(range(width), range(height)))
    allow = {(0, 0): board - rooms}
    for a, family in enumerate(pages, 1):
        allow[a, 1] = set().union(*map(outline, family))
        allow[a, 2] = set().union(*map(points, family))
    poses = {(x,) + c for c, where in allow.items() for x in where}
    near = {}
    for (x, y), a, h in poses:
        close = [((x + i, y + j), a, h) for i, j in ((1, 0), (-1, 0), (0, 1), (0, -1))]
        close += [((x, y),) + c for c in slider_steps(a, h)]
        near[(x, y), a, h] = {q for q in close if q in poses}
    return near, squares_of(near)


S3 = list(permutations(range(3)))
ONE = (0, 1, 2)


def times(a, b):
    return tuple(b[i] for i in a)


def inverse(a):
    return tuple(sorted(range(3), key=a.__getitem__))


def maps_of_space(near, squares):
    """Number of homomorphisms from the group of closed walks to the permutations of three letters."""
    number, count = {}, 0
    for p in near:
        for q in near[p]:
            if p < q:
                number[p, q], number[q, p] = (count, 1), (count, -1)
                count += 1
    value, root = [None] * count, min(near)
    seen, stack = {root}, [root]
    while stack:
        p = stack.pop()
        for q in near[p]:
            if q not in seen:
                seen.add(q)
                stack.append(q)
                value[number[p, q][0]] = ONE
    rules = [[number[e] for e in zip(s, s[1:] + s[:1])] for s in squares]
    touch = [[] for _ in range(count)]
    for r, rule in enumerate(rules):
        for n, _ in rule:
            touch[n].append(r)

    def spread(work, trail):
        """Fill in every side that is forced. Returns False on a contradiction."""
        while work:
            rule = rules[work.pop()]
            open_sides = [k for k, (n, _) in enumerate(rule) if value[n] is None]
            if len(open_sides) > 1:
                continue
            k = open_sides[0] if open_sides else 0
            total = ONE
            for n, e in rule[k + 1:] + rule[:k] + ([] if open_sides else [rule[k]]):
                total = times(total, value[n] if e > 0 else inverse(value[n]))
            if open_sides:
                n, e = rule[k]
                value[n] = inverse(total) if e > 0 else total
                trail.append(n)
                work += touch[n]
            elif total != ONE:
                return False
        return True

    def search(k):
        while k < count and value[k] is not None:
            k += 1
        if k == count:
            return 1
        found = 0
        for g in S3:
            value[k] = g
            trail = [k]
            if spread(list(touch[k]), trail):
                found += search(k + 1)
            for n in trail:
                value[n] = None
        return found
    return search(0) if spread(list(range(len(rules))), []) else 0


def maps_of_presentation(s, words):
    count = 0
    for images in product(S3, repeat=s):
        good = True
        for w in words:
            total = ONE
            for c in w:
                total = times(total, images[c - 1] if c > 0 else inverse(images[-c - 1]))
            good &= total == ONE
        count += good
    return count


def betti(near, squares, p):
    steps, first, second = boundaries(near, squares)
    a, b = rank(first, p), rank(second, p)
    return len(near) - a, len(steps) - a - b, len(squares) - b


def betti_of_presentation(s, words, p):
    r = rank([{g: sum((c == g) - (c == -g) for c in w) for g in range(1, s + 1)} for w in words], p)
    return 1, s - r, len(words) - r


# ---------------------------------------------------------------- a plate and a tilting stool as solids

ALPHA, DEEP = Fraction(3, 4), 10
STOOL = [[(0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 1, 0), (1, 1, 0)],
         [(0, 0, 0), (-1, 0, 0), (-2, 0, 0), (-2, 1, 0), (-1, 1, 0)],
         [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 2), (0, 1, 1)]]


def foot_bounds(home, pages):
    """For every board point the lowest and highest legal height of each of the three feet."""
    step = lambda mark: {"_": 0, "o": 2}.get(mark, 1)
    out = {}
    for x in home:
        one, two, three = (step(p.get(x, "_")) for p in pages)
        out[x] = ((-two, one), (0 if home[x] == "." else 1, 1), (0, three))
    return out


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def blocks_meet(one, two):
    """Do two open parallelepipeds (center, three half edges) overlap? Exact."""
    gap, edges = [b - a for a, b in zip(one[0], two[0])], one[1] + two[1]
    for (a, b, c), (d, e, f) in combinations(edges, 2):
        n = (b * f - c * e, c * d - a * f, a * e - b * d)
        if any(n) and abs(dot(n, gap)) >= sum(abs(dot(n, g)) for g in edges):
            return False
    return True


def tilt(heights, lever):
    """True rotation and lift that bring feet over (0,0), (lever,0), (0,lever) near the given heights."""
    a, b, c = heights
    x, y = Fraction(c - a) / lever, -Fraction(b - a) / lever
    n = 4 + x * x + y * y
    return (((4 + x * x - y * y) / n, 2 * x * y / n, 4 * y / n),
            (2 * x * y / n, (4 - x * x + y * y) / n, -4 * x / n),
            (-4 * y / n, 4 * x / n, (4 - x * x - y * y) / n)), (0, 0, Fraction(a))


def stool_places(bounds, lever):
    """Four places of contact: origin, columns of the plate, pin of the stool. The first two share a pin."""
    h = ALPHA / 2
    def block(x, y, low, high):
        return ((Fraction(x), Fraction(y), (Fraction(low) + high) / 2),
                ((h, 0, 0), (0, h, 0), (0, 0, (Fraction(high) - low) / 2)))
    out = []
    for origin, foot, below in (((0, 0, 0), 0, True), ((0, 0, DEEP), 0, False),
                                ((lever, 0, 0), 1, True), ((0, lever, 0), 2, False)):
        columns = []
        for (i, j), limits in bounds.items():
            low, high = limits[foot]
            if below and low > (-2, 0, 0)[foot]:
                columns.append(block(-i, -j, -DEEP, low - 1 + ALPHA))
            if not below and high < (2, 1, 2)[foot]:
                columns.append(block(-i, -j, high + 1 - ALPHA, DEEP))
        out.append((origin, columns, block(0, 0, 0, DEEP) if below else block(0, 0, -DEEP, 0)))
    return out


def solids_meet(places, x, heights, lever):
    turn, lift = tilt(heights, lever)
    move = lambda v: tuple(dot(r, v) for r in turn)
    for origin, columns, (center, edges) in places:
        middle = move([a + b for a, b in zip(origin, center)])
        pin = tuple(a + b - c for a, b, c in zip(middle, lift, origin)), tuple(map(move, edges))
        for (a, b, c), sides in columns:
            a, b = a + x[0], b + x[1]
            if abs(a - pin[0][0]) < 1 and abs(b - pin[0][1]) < 1 and blocks_meet(((a, b, c), sides), pin):
                return True
    return False


def in_boxes(bounds, x, heights, size):
    """Is the pose in an open box of this half width around a forbidden grid point?"""
    return any(abs(x[0] - i) < size and abs(x[1] - j) < size and
               any(h < low - 1 + size or h > high + 1 - size for h, (low, high) in zip(heights, limits))
               for (i, j), limits in bounds.items())


CORNER_CUT = ["""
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
o o o o _
o C . o o
o o o . o
_ _ o B o
_ _ o o o
"""]


if __name__ == "__main__":
    out, near, squares, home = report()
    for k, v in out.items():
        print(f"{k}: {v}")
    walk = lap((1, 1), home)
    used, last = replay(walk, shrink_twice(near, squares, walk), squares)
    print(f"two laps around A shrink in {len(used)} changes that use {len(set(used))} different squares")
    print("with one corner cut from page BC:", {k: v for k, v in report(page_texts=CORNER_CUT)[0].items()
                                                if k in ("poses", "steps", "squares", "surface", "H1")})
    for name, c in controllers().items():
        print(f"{name}: {len(c[0])} settings, {fiber_cases(*c)} cases of the fiber lemma")
    for s, words in [(0, [[]]), (1, [[1, 1]]), (1, [[1, 1, -1]]), (2, [[1, 2, -1, -2]]), (2, [[2, 1, 1, -2, -1, -1, -1]])]:
        plan = text_plan(s, words)
        check_plan(*plan)
        n, q = plan_space(*plan)
        maps = maps_of_space(n, q) if len(n) < 1000 else "not counted"
        print(s, words, len(n), "poses, Betti numbers mod 2", betti(n, q, 2), "maps to S3", maps)
