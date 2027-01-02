"""Puzzles on two dials, two sliders, or a dial and a slider.

A table gives the name that the window shows for each pair of clicks. Rows belong to the first part,
columns to the second. A dot (None) is a blocked setting. A part wraps around if it is a dial.

    python -B lab/two_dials.py             the tables of research/universal/two_dials.md and their checks
    python -B lab/two_dials.py --search    smallest tables, needs the package python-sat (about ten minutes)

The search asks for disjoint connected sets of cells, every two of them next to each other. A SAT solver
decides it. "no" answers rest on that solver. The checks of the tables need nothing but Python.
"""
from itertools import combinations
from math import atan2, cos, hypot, pi, sin, sqrt
import random
import sys


def table(text):
    return [[None if c == "." else int(c) for c in line.split()] for line in text.strip().splitlines()]


SEVEN = table("""
0 1 1 2 2 0
3 3 2 2 4 4
5 6 6 4 4 5
0 0 1 1 5 5
""")
SIX_DIALS = table("""
0 0 1 2
3 4 1 1
3 4 4 2
5 5 1 2
""")
FIVE_DIALS = table("""
3 4 2
1 1 1
0 0 0
""")
FOUR_SLIDERS = table("""
2 2 0
2 3 0
2 1 1
""")
FOUR_RING = table("""
2 3
1 1
0 0
""")
FIVE_WINDOW = table("""
0 0 0 1 1 1
0 2 2 3 4 2
0 4 1 0 0 2
3 3 3 3 3 2
""")
SIX_WINDOW = table("""
0 1 1 1 1 2 2 0
0 5 3 3 4 4 2 0
0 5 2 0 0 5 2 0
0 5 2 1 1 5 3 0
0 5 4 4 3 3 3 0
0 0 0 0 0 0 0 0
""")


# ---------------------------------------------------------------- tables

def cells(a, b):
    return [(i, j) for i in range(a) for j in range(b)]


def neighbors(a, b, first_dial, second_dial, p):
    """Settings one click away."""
    i, j = p
    out = set()
    for d in (1, -1):
        if first_dial or 0 <= i + d < a:
            out.add(((i + d) % a, j))
        if second_dial or 0 <= j + d < b:
            out.add((i, (j + d) % b))
    return sorted(out - {p})


def sides(a, b, first_dial, second_dial):
    return sorted({tuple(sorted((p, q))) for p in cells(a, b)
                   for q in neighbors(a, b, first_dial, second_dial, p)})


def regions(t, first_dial, second_dial):
    """Connected sets of settings with one name. Returns the region number of each legal setting."""
    a, b = len(t), len(t[0])
    where = {}
    for p in cells(a, b):
        if t[p[0]][p[1]] is None or p in where:
            continue
        where[p], todo = (n := len(set(where.values()))), [p]
        while todo:
            q = todo.pop()
            for r in neighbors(a, b, first_dial, second_dial, q):
                if r not in where and t[r[0]][r[1]] == t[p[0]][p[1]]:
                    where[r] = n
                    todo.append(r)
    return where


def next_names(t, first_dial, second_dial):
    """For each region its name and the names that can come next."""
    where = regions(t, first_dial, second_dial)
    out = {n: (t[p[0]][p[1]], set()) for p, n in where.items()}
    for p, n in where.items():
        for q in neighbors(len(t), len(t[0]), first_dial, second_dial, p):
            if where.get(q, n) != n:
                out[n][1].add(t[q[0]][q[1]])
    return out


def plays_rooms(t, first_dial, second_dial):
    """Does every other name come next from every setting?"""
    names = {c for row in t for c in row if c is not None}
    return all(nxt == names - {name} for name, nxt in next_names(t, first_dial, second_dial).values())


def one_place(t, first_dial, second_dial):
    found = [name for name, _ in next_names(t, first_dial, second_dial).values()]
    return len(found) == len(set(found))


def touching(t, first_dial, second_dial):
    """Numbers of regions and of touching pairs of regions."""
    where = regions(t, first_dial, second_dial)
    pairs = {frozenset((where[p], where[q])) for p, q in sides(len(t), len(t[0]), first_dial, second_dial)
             if p in where and q in where and where[p] != where[q]}
    return len(set(where.values())), len(pairs)


# ---------------------------------------------------------------- search

def least_reach(n, rooms):
    """How far a region can spread from its middle. With six or more rooms a single cell has too few
    neighbors, so every region has two cells or more."""
    small = 2 if rooms >= 6 else 1
    return max(1, (n - small * (rooms - 1)) // 2)


def find_rooms(rooms, a, b, first_dial, second_dial):
    """One connected region for each room, every two touching. None if there is no such table."""
    from itertools import count
    from pysat.solvers import Cadical153
    board = cells(a, b)
    depth = least_reach(a * b, rooms)
    if a * b < rooms:
        return None
    near = {p: neighbors(a, b, first_dial, second_dial, p) for p in board}
    new = count(1)
    x = {(p, r): next(new) for p in board for r in range(rooms)}
    d = {(p, t): next(new) for p in board for t in range(depth + 1)}
    clauses = []
    for p in board:
        for r, s in combinations(range(rooms), 2):
            clauses.append([-x[p, r], -x[p, s]])
        clauses.append([-d[p, 0]] + [x[p, r] for r in range(rooms)])
        for r in range(rooms):
            clauses.append([-x[p, r], d[p, depth]])
        for t in range(1, depth + 1):
            ways = []
            for q in near[p]:
                w = next(new)
                ways.append(w)
                clauses.append([-w, d[q, t - 1]])
                for r in range(rooms):
                    clauses.append([-w, -x[p, r], x[q, r]])
            clauses.append([-d[p, t], d[p, t - 1]] + ways)
    for r in range(rooms):
        for p, q in combinations(board, 2):
            clauses.append([-d[p, 0], -d[q, 0], -x[p, r], -x[q, r]])
    for i, p in enumerate(board):            # rooms are numbered in the order of their first cells
        for r in range(1, rooms):
            clauses.append([-x[p, r]] + [x[q, r - 1] for q in board[:i]])
    for r, s in combinations(range(rooms), 2):
        ways = []
        for p, q in sides(a, b, first_dial, second_dial):
            for u, v in ((p, q), (q, p)):
                w = next(new)
                ways.append(w)
                clauses += [[-w, x[u, r]], [-w, x[v, s]]]
        clauses.append(ways)
    with Cadical153(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        true = {v for v in solver.get_model() if v > 0}
    return [[next((r for r in range(rooms) if x[(i, j), r] in true), None) for j in range(b)]
            for i in range(a)]


def find_window(names, a, b, first_dial, second_dial, depth=None):
    """Names may repeat. From every setting every other name can come next after at most `depth` quiet
    steps. The default depth is no restriction."""
    from itertools import count
    from pysat.solvers import Cadical153
    board = cells(a, b)
    depth = a * b - names if depth is None else depth
    near = {p: neighbors(a, b, first_dial, second_dial, p) for p in board}
    new = count(1)
    x = {(p, r): next(new) for p in board for r in range(names)}
    z = {(p, w, t): next(new) for p in board for w in range(names) for t in range(depth + 1)}
    clauses = []
    for i, p in enumerate(board):
        for r, s in combinations(range(names), 2):
            clauses.append([-x[p, r], -x[p, s]])
        same = {}
        for q in near[p]:
            same[q] = next(new)
            for r in range(names):
                clauses.append([-same[q], -x[p, r], x[q, r]])
        for w in range(names):
            clauses.append([-z[p, w, 0]] + [x[q, w] for q in near[p]])
            for t in range(1, depth + 1):
                ways = []
                for q in near[p]:
                    y = next(new)
                    ways.append(y)
                    clauses += [[-y, same[q]], [-y, z[q, w, t - 1]]]
                clauses.append([-z[p, w, t], z[p, w, t - 1]] + ways)
            for r in range(names):
                if r != w:
                    clauses.append([-x[p, r], z[p, w, depth]])
        for r in range(1, names):
            clauses.append([-x[p, r]] + [x[q, r - 1] for q in board[:i]])
    clauses.append([x[p, 0] for p in board])
    with Cadical153(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        true = {v for v in solver.get_model() if v > 0}
    return [[next((r for r in range(names) if x[(i, j), r] in true), None) for j in range(b)]
            for i in range(a)]


def sizes(limit, same_kind):
    """All tables with at most `limit` settings. If both parts are of one kind, one order is enough."""
    for n in range(1, limit + 1):
        for a in range(1, n + 1):
            if n % a == 0 and (not same_kind or a <= n // a):
                yield n, a, n // a


def smallest(rooms, first_dial, second_dial, limit):
    """All smallest tables with one region for each room."""
    found = []
    for n, a, b in sizes(limit, first_dial == second_dial):
        if found and n > found[0][0]:
            break
        t = find_rooms(rooms, a, b, first_dial, second_dial)
        if t:
            found.append((n, a, b, t))
    return found


# ---------------------------------------------------------------- solids: fingers on two shafts

def segment_gap(p, q, r, s):
    """Distance of the segments pq and rs in the plane."""
    def cross(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

    def point(a, b, c):
        ux, uy = c[0] - b[0], c[1] - b[1]
        t = max(0.0, min(1.0, ((a[0] - b[0]) * ux + (a[1] - b[1]) * uy) / (ux * ux + uy * uy)))
        return hypot(a[0] - b[0] - t * ux, a[1] - b[1] - t * uy)

    if cross(p, q, r) * cross(p, q, s) < 0 and cross(r, s, p) * cross(r, s, q) < 0:
        return 0.0
    return min(point(p, r, s), point(q, r, s), point(r, p, q), point(s, p, q))


def fingers_meet(x, y, w):
    """Axles at distance 2, fingers of length 1 and half-width w. Angles are measured from the line
    between the axles."""
    return segment_gap((0, 0), (cos(x), sin(x)), (2, 0), (2 - cos(y), sin(y))) <= 2 * w


def patch_bounds_hold(w, samples, rng):
    """The blocked patch contains |x|,|y| <= w/2 and lies in |x|,|y| <= pi sqrt(w)."""
    for _ in range(samples):
        x, y = rng.uniform(-w / 2, w / 2), rng.uniform(-w / 2, w / 2)
        if not fingers_meet(x, y, w):
            return False
        x, y = rng.uniform(-pi, pi), rng.uniform(-pi, pi)
        if fingers_meet(x, y, w) and max(abs(x), abs(y)) > pi * sqrt(w):
            return False
    return True


# ---------------------------------------------------------------- solids: three pegs on one plate or ball

def plate_pose(corners, t):
    """Turn by t[i] around corner i, one after the other. Returns where the three pegs go."""
    pegs = list(corners)
    for c, angle in zip(corners, t):
        pegs = [(c[0] + cos(angle) * (p[0] - c[0]) - sin(angle) * (p[1] - c[1]),
                 c[1] + sin(angle) * (p[0] - c[0]) + cos(angle) * (p[1] - c[1])) for p in pegs]
    return pegs


def plate_error(corners, t):
    """Largest difference between the true place of a peg and the place read from the other two angles."""
    worst = 0.0
    for i, (p, q) in enumerate(zip(corners, plate_pose(corners, t))):
        dx = dy = 0.0
        for j, c in enumerate(corners):
            if j != i:
                dx -= t[j] * (p[1] - c[1])
                dy += t[j] * (p[0] - c[0])
        worst = max(worst, hypot(q[0] - p[0] - dx, q[1] - p[1] - dy))
    return worst


def ball_error(dirs, t):
    """The same for a ball with three pegs at unit directions."""
    def cross(a, b):
        return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])

    omega = tuple(sum(t[j] * dirs[j][k] for j in range(3)) for k in range(3))
    size = sqrt(sum(c * c for c in omega))
    if size == 0:
        return 0.0
    axis = tuple(c / size for c in omega)
    worst = 0.0
    for i, p in enumerate(dirs):
        along = sum(a * b for a, b in zip(axis, p))
        ap = cross(axis, p)
        true = [p[k] * cos(size) + ap[k] * sin(size) + axis[k] * along * (1 - cos(size)) for k in range(3)]
        read = list(p)
        for j in range(3):
            if j != i:
                c = cross(dirs[j], p)
                read = [read[k] + t[j] * c[k] for k in range(3)]
        worst = max(worst, sqrt(sum((a - b) ** 2 for a, b in zip(true, read))))
    return worst


# ---------------------------------------------------------------- report

def show(t):
    return "\n".join("   " + " ".join("." if c is None else str(c) for c in row) for row in t)


TABLES = (
    ("seven rooms on two dials", SEVEN, True, True, True),
    ("six rooms on two dials", SIX_DIALS, True, True, True),
    ("five rooms on two dials", FIVE_DIALS, True, True, True),
    ("four rooms on a dial and a slider", FOUR_RING, True, False, True),
    ("four rooms on two sliders", FOUR_SLIDERS, False, False, True),
    ("five names on two sliders, names repeat", FIVE_WINDOW, False, False, False),
    ("six names on two sliders, names repeat", SIX_WINDOW, False, False, False),
)


def main():
    for title, t, u, v, single in TABLES:
        ok = plays_rooms(t, u, v) and (one_place(t, u, v) or not single)
        r, e = touching(t, u, v)
        print(f"{title}: {len(t)} by {len(t[0])}, {r} regions, {e} touching pairs, {'ok' if ok else 'WRONG'}")
        print(show(t))
    if "--search" in sys.argv:
        for title, rooms, u, v, limit in (("two sliders", 4, 0, 0, 9), ("dial and slider", 4, 1, 0, 6),
                                          ("two dials", 4, 1, 1, 6), ("two dials", 5, 1, 1, 9),
                                          ("two dials", 6, 1, 1, 16), ("two dials", 7, 1, 1, 24)):
            got = smallest(rooms, bool(u), bool(v), limit)
            print(f"{rooms} rooms on {title}: smallest "
                  + ", ".join(f"{a} by {b}" for _, a, b, _ in got), flush=True)
        # tables with one or two rows cannot hold five names: see the note
        for a, b in ((3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (4, 4), (4, 5), (4, 6)):
            print(f"five names on two sliders {a} by {b}:", "yes" if find_window(5, a, b, False, False) else "no",
                  flush=True)


if __name__ == "__main__":
    main()
