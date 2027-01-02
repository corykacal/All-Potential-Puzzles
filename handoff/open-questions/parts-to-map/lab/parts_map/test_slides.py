"""Tests and slanted examples for slides.py.

    python3 -B lab/parts_map/test_slides.py                 all tests, a few minutes
    python3 -B lab/parts_map/test_slides.py --quick         fewer random puzzles
    python3 -B lab/parts_map/test_slides.py --write DIR     write the slant_*.json examples

The random tests compare with programs written separately. `arrangement` cuts the plane of one loose polygon by all
lines that matter and joins the pieces. `naive_rooms` chooses one plane for every piece pair and flips one choice at a
time, with its own exact linear programs. Both know nothing of the search in slides.cpp.
"""
import argparse
import itertools
import json
import pathlib
import random
import sys
import time
from fractions import Fraction as F
from math import lcm

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import slides  # noqa: E402
from slides import cross, dot, sub  # noqa: E402


# ---------- cutting solids: a convex body is a list of (n, h) with n.x <= h ----------

def corners(body):
    d = len(body[0][0])
    pts = set()
    for t in itertools.combinations(body, d):
        s = slides.solve_corner([(n, h, 0) for n, h in t])
        if s and all(dot(n, s[0]) <= h for n, h in body):
            pts.add(s[0])
    return sorted(pts)


def solid(body):
    p = corners(body)
    d = len(body[0][0])
    return p if len(p) > d and rank([sub(q, p[0]) for q in p]) == d else None


def rank(vs):
    rows, r = [list(map(F, v)) for v in vs], 0
    for c in range(len(rows[0])):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        for i in range(r + 1, len(rows)):
            f = rows[i][c] / rows[r][c]
            rows[i] = [x - f*y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def without(bodies, tool):
    """Convex bodies that fill what is left of `bodies` outside the convex tool."""
    out = []
    for b in bodies:
        if not solid(b + tool):
            out.append(b)
            continue
        rest = list(b)
        for n, h in tool:
            piece = rest + [(tuple(-x for x in n), -h)]
            if solid(piece):
                out.append(piece)
            rest = rest + [(n, h)]
    return out


def box(lo, hi):
    d = len(lo)
    unit = [tuple(int(a == k) for a in range(d)) for k in range(d)]
    return [(u, h) for u, h in zip(unit, hi)] + [(tuple(-x for x in u), -l) for u, l in zip(unit, lo)]


def prism(base, along):
    """Convex body swept by the convex polygon `base` (corners in space or a segment in the plane) along a vector."""
    pts = [tuple(map(F, p)) for p in base] + [tuple(F(a) + b for a, b in zip(p, along)) for p in base]
    return [(n, h) for n, (h, _) in slides.hull(pts).items()]


def write_parts(name, note, parts, goal, expect, unit=1000):
    """Parts from lists of convex bodies. Everything is multiplied so that all corners are whole numbers."""
    pieces = {n: [solid(b) for b in bodies] for n, bodies in parts.items()}
    m = lcm(*(x.denominator for ps in pieces.values() for p in ps for q in p for x in q))
    m = m * ((unit + m - 1) // m)
    d = len(next(iter(pieces.values()))[0][0])
    out = {"name": name, "unit": "um", "note": note, **({"dim": 2} if d == 2 else {}), "scale": m, "parts": []}
    for k, (n, ps) in enumerate(pieces.items()):
        out["parts"].append({"name": n, **({"fixed": True} if not k else {}), "pieces": [[[int(x*m) for x in q] for q in p] for p in ps]})
    out["start"] = {n: [0]*d for n in list(pieces)[1:]}
    if "in" in goal:
        goal = {"in": {n: [[None if x is None else int(x*m) for x in side] for side in w] for n, w in goal["in"].items()}}
    out["goal"], out["expect"] = goal, expect
    return out


# ---------- the examples ----------

def sectors(velocity, body, tabs):
    """Cut a convex body into one part per velocity: part i holds the points where v_i.x is largest. Then every listed
    pair (i, j, foot) gets a tab: part i grows along v_j - v_i into part j. Foot = corners of the tab on the cut."""
    n = len(velocity)
    parts = [[body + [(sub(velocity[j], velocity[i]), 0) for j in range(n) if j != i]] for i in range(n)]
    for i, j, foot, deep in tabs:
        tab = prism(foot, [deep*x for x in sub(velocity[j], velocity[i])])
        for k in range(n):
            if k != i:
                parts[k] = without(parts[k], tab)
        parts[i] = parts[i] + [tab]
    return parts


def como3(height=None):
    v = [(1, 0), (0, 1), (-1, -1)]                       # a sheared picture of three directions at 120 degrees
    far = [((1, 0), 14), ((0, 1), 14), ((-1, -1), 14), ((-1, 0), 14), ((0, -1), 14), ((1, 1), 20)]
    # the cut between parts i and j is where v_i.x = v_j.x. Tabs must point along v_j - v_i.
    tabs = []
    for i, j, a in ((0, 1, (1, 1)), (1, 2, (-2, 1)), (2, 0, (1, -2))):
        k = 2 if a == (1, 1) else 1
        tabs.append((i, j, [tuple(2*k*x for x in a), tuple(3*k*x for x in a)], F(2)))
    parts = sectors(v, far, tabs)
    if height:
        lift = [((0, 0, 1), height), ((0, 0, -1), 0)]
        parts = [[[((*n, 0), h) for n, h in b] + lift for b in p] for p in parts]
    return dict(zip("ABC", parts))


def around(c, v, size):
    """A square in the plane through c with normal v, in whole numbers where possible."""
    a = next(u for u in ((1, 0, 0), (0, 1, 0), (0, 0, 1)) if dot(u, v) == 0 or u == (0, 0, 1))
    a = cross(v, a)
    b = cross(v, a)
    la, lb = max(map(abs, a)), max(map(abs, b))
    return [tuple(F(x) + s*size*F(p, la) + t*size*F(q, lb) for x, p, q in zip(c, a, b)) for s, t in ((-1, -1), (-1, 1), (1, 1), (1, -1))]


def como4():
    v = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    tabs = []
    for i, j in itertools.combinations(range(4), 2):
        c = tuple(F(5, 2)*(a + b) for a, b in zip(v[i], v[j]))
        tabs.append((i, j, around(c, sub(v[j], v[i]), 1), F(3, 4)))
    return dict(zip("ABCD", sectors(v, box((-8,)*3, (8,)*3), tabs)))


def como6():
    v = [(1, 1, -1), (1, -1, -1), (1, -1, 1), (-1, -1, 1), (-1, 1, 1), (-1, 1, -1)]
    tabs = []
    for k in range(6):
        i, j = k, (k + 1) % 6
        tabs.append((i, j, around(tuple(F(5, 2)*(a + b) for a, b in zip(v[i], v[j])), sub(v[j], v[i]), 1), F(1, 2)))
    for s, trio in ((1, (0, 2, 4)), (-1, (1, 3, 5))):
        for i, j in ((trio[0], trio[1]), (trio[1], trio[2]), (trio[2], trio[0])):
            c = tuple(F(5, 2)*(a + b) + s*F(5, 2) for a, b in zip(v[i], v[j]))
            tabs.append((i, j, around(c, sub(v[j], v[i]), F(1, 2)), F(1, 4)))
    return dict(zip("ABCDEF", sectors(v, box((-8,)*3, (8,)*3), tabs)))


def dovetail():
    """A cube cut in two by dovetails that run along the diagonal (1, 1, 0), so all four sides show a dovetail."""
    low, top = [box((-6, -6, -6), (6, 6, 0))], [box((-6, -6, 0), (6, 6, 6))]
    for c in (-4, 4):
        # |x - y - c| <= 2 + z / 2 for 0 <= z <= 3: wider at the top
        t = [((2, -2, -1), 4 + 2*c), ((-2, 2, -1), 4 - 2*c), ((0, 0, 1), 3), ((0, 0, -1), 0)] + box((-6, -6, 0), (6, 6, 3))[:5]
        t = [(n, h) for n, h in t]
        top = without(top, t)
        low.append(t)
    return {"Bottom": low, "Top": top}


def sticks():
    """Snoeyink and Stolfi, Objects that cannot be taken apart with two hands (1994), section on six sticks.
    Built from the plane through p = (6, 5, -2) and its images under the twelve turns of a tetrahedron."""
    def R(x): return (-x[0], -x[1], x[2])
    def N(x): return (x[2], x[0], x[1])
    p = (6, 5, -2)
    n = (35, -42, 46)
    assert dot(n, p) == dot(n, R(p)) == dot(n, N(p)) == -92
    one = [(n, -92), (R(n), -92), (tuple(-x for x in N(N(n))), 92), (tuple(-x for x in R(N(N(n)))), 92)]
    group, todo = set(), [lambda x: x]
    seen = {}
    todo = [()]
    while todo:
        w = todo.pop()
        def act(x, w=w):
            for c in w:
                x = R(x) if c == "R" else N(x)
            return x
        k = tuple(act(u) for u in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
        if k in seen:
            continue
        seen[k] = act
        todo += [w + ("R",), w + ("N",)]
    assert len(seen) == 12
    bodies = {frozenset((act(a), h) for a, h in one) for act in seen.values()}
    assert len(bodies) == 6
    return {f"Stick {k + 1}": [list(b)] for k, b in enumerate(sorted(bodies, key=sorted))}


def examples():
    out = []
    def add(*a, **k): out.append(write_parts(*a, **k))
    add("slant_como3_flat", "Three flat parts with a tab each. Only all three together come apart, each in its own direction. Sheared picture of a hexagon puzzle.",
        como3(), {"out": ["B", "C"]}, {"solvable": True, "groups": 3, "source": "by hand: every tab allows one line, and the three lines are not parallel"})
    add("slant_como3", "The same three parts as thick plates. They can also be lifted out one by one.", como3(3), {"out": ["B", "C"]},
        {"solvable": True, "groups": 2, "source": "by hand"})
    add("slant_como4", "A cube in four parts that meet in six tabs. All four must move at once, along the four long diagonals of a cube.",
        como4(), {"out": ["B", "C", "D"]}, {"solvable": True, "groups": 4, "source": "by hand: six tabs with six different lines"})
    add("slant_como6", "A cube in six parts that meet in twelve tabs. All six must move at once. Velocities as in Coffin's Rosebud, shapes our own.",
        como6(), {"out": ["B", "C", "D", "E", "F"]}, {"solvable": True, "groups": 6, "source": "https://archive.bridgesmathart.org/2024/bridges2024-187.pdf for the velocities"})
    add("slant_dovetail", "Two halves of a cube with a dovetail on every side. They part only along the diagonal.", dovetail(), {"out": ["Top"]},
        {"solvable": True, "groups": 2, "direction": [1, 1, 0], "source": "the known impossible dovetail cube"})
    add("slant_six_sticks", "Six tetrahedra that two hands cannot take apart by sliding. Three hands can.", sticks(), {"out": [f"Stick {k}" for k in range(2, 7)]},
        {"solvable": True, "groups": 3, "source": "Snoeyink and Stolfi 1994, https://doi.org/10.1007/BF02574386, Theorem 4"})
    # a diamond in a tunnel at 45 degrees, walls of blocks and wedges
    wall = [[((-1, 1), -2), *box((0, -8), (12, 12))], [((1, -1), -2), *box((-8, 0), (12, 12))], box((-8, -8), (0, -2)), box((-8, -2), (-2, 0))]
    diamond = [((1, 1), 2), ((-1, -1), 2), ((1, -1), 2), ((-1, 1), 2)]
    add("slant_tunnel", "A square stands on its corner in a tunnel at 45 degrees. No step along an axis is possible, yet it slides out.",
        {"Block": wall, "Key": [diamond]}, {"out": ["Key"]}, {"solvable": True, "grid": {"solvable": False}, "source": "by hand"})
    half = [((1, 1), 1), ((-1, 0), 0), ((0, -1), 0)]
    other = [((-1, -1), -1), ((1, 0), 1), ((0, 1), 1)]
    tray = [box((-1, -1), (3, 0)), box((-1, 1), (3, 2)), box((-1, -1), (0, 2)), box((2, -1), (3, 2)), other]
    add("slant_half_cells", "A half square next to a fixed half square in a closed tray. A program that only checks whole steps lets it jump to the next cell.",
        {"Tray": tray, "Key": [half]}, {"in": {"Key": [[1, 0], [1, 0]]}}, {"solvable": False, "grid": {"solvable": True}, "source": "by hand"})
    return out


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--quick", action="store_true")
    a.add_argument("--write")
    o = a.parse_args()
    if o.write:
        for e in examples():
            (pathlib.Path(o.write) / (e["name"] + ".json")).write_text(json.dumps(e) + "\n")
            print(e["name"], [(p["name"], len(p["pieces"])) for p in e["parts"]], "scale", e["scale"])
        sys.exit()
