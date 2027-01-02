"""Critical clearances of puzzles with flat faces, in exact fractions.

    python -B lab/clearance_critical.py                     the Sliders kit at its default size
    python -B lab/clearance_critical.py --pitch 14 --gap 1  other print settings
    python -B lab/clearance_critical.py --corner 1/10       a bar that turns round a corner

Theory: research/universal/clearance_critical.md. Parts only slide in everything about
Sliders. `opening` is the exact linear test for one position, for sliding and for turning.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations, product


# ---- The linear test --------------------------------------------------------

def opening(rows):
    """Exact answer to: is there a v with row . v > 0 for every row?

    Returns ("opens", v), or ("jammed", weights) with weights >= 0 that are not all
    zero and add the rows up to nothing. Either answer is checked before it is returned.
    """
    rows = [[F(x) for x in r] for r in rows]
    if not rows:
        return "opens", []
    n, m = len(rows[0]), len(rows)
    # Find weights l >= 0 with sum l = 1 and sum l*row = 0 by the simplex method with
    # one artificial variable per equation and Bland's rule.
    table = [[rows[j][i] for j in range(m)] + [F(i == k) for k in range(n+1)] + [F(0)]
             for i in range(n)]
    table.append([F(1)]*m + [F(n == k) for k in range(n+1)] + [F(1)])
    basis = [m+k for k in range(n+1)]
    cost = [-sum(t[j] for t in table) for j in range(m)] + [F(0)]*(n+1) + [-sum(t[-1] for t in table)]
    while True:
        enter = next((j for j in range(m) if cost[j] < 0), None)
        if enter is None:
            break
        ratio = [(t[-1]/t[enter], basis[i], i) for i, t in enumerate(table) if t[enter] > 0]
        i = min(ratio)[2]
        pivot = table[i][enter]
        table[i] = [x/pivot for x in table[i]]
        for k, t in enumerate(table):
            if k != i and t[enter]:
                f = t[enter]
                table[k] = [x-f*y for x, y in zip(t, table[i])]
        f = cost[enter]
        cost = [x-f*y for x, y in zip(cost, table[i])]
        basis[i] = enter
    if cost[-1] == 0:
        weights = [F(0)]*m
        for i, b in enumerate(basis):
            if b < m:
                weights[b] = table[i][-1]
        assert min(weights) >= 0 and sum(weights) == 1
        assert all(sum(w*r[i] for w, r in zip(weights, rows)) == 0 for i in range(n))
        return "jammed", weights
    v = [cost[m+i]-1 for i in range(n)]
    assert all(sum(a*b for a, b in zip(r, v)) > 0 for r in rows)
    return "opens", v


# ---- Blocks that slide in a box ----------------------------------------------

def rows(sizes):
    """All (number of blocks, sum of their sizes) for sets of blocks along one axis."""
    sums = {(0, 0)}
    for s in sizes:
        sums |= {(k+1, t+s) for k, t in sums}
    return sums - {(0, 0)}


def row_values(sizes, room, pitch):
    """Clearances at which some row of blocks exactly fills the room, with all such rows.

    A block of s cells is s*pitch - g long and the room is room*pitch, so k blocks with
    c cells in all fill it exactly when g = (c - room)*pitch/k. Sizes at g < 0 are left out.
    """
    values = {}
    for k, c in sorted(rows(sizes)):
        if c >= room:
            values.setdefault(F((c-room)*pitch)/k, []).append((k, c))
    return values


def face_error(sizes, room, pitch, gap):
    """Error per printed face below which no row changes between fitting and not fitting."""
    best = None
    for k, c in rows(sizes):
        slack = abs(room*pitch-(c*pitch-k*gap))
        e = F(slack)/(2*(k+1))
        best = e if best is None else min(best, e)
    return best


def contacts(blocks, room, places):
    """Touching faces of open rectangles. Returns rows for `opening`, or None if two overlap.

    `blocks` has (width, height), `places` the lower corner of every block. The unknowns are
    vx, vy of block 0, then of block 1 and so on. A face counts when it lies on the contact,
    also at a corner.
    """
    n, out = len(blocks), []
    unit = lambda *pairs: [F(sum(c for j, c in pairs if j == i)) for i in range(2*n)]
    for i, (b, p) in enumerate(zip(blocks, places)):
        for a in (0, 1):
            if p[a] < 0 or p[a]+b[a] > room:
                return None
            if p[a] == 0:
                out.append((unit((2*i+a, 1)), ("wall", i, a)))
            if p[a]+b[a] == room:
                out.append((unit((2*i+a, -1)), (i, "wall", a)))
    for i, j in combinations(range(n), 2):
        gaps = [(places[v][a]-places[u][a]-blocks[u][a], u, v, a)
                for u, v in ((i, j), (j, i)) for a in (0, 1)]
        top = max(g for g, *_ in gaps)
        if top < 0:
            return None
        if top == 0:
            out += [(unit((2*v+a, 1), (2*u+a, -1)), (u, v, a)) for g, u, v, a in gaps if g == 0]
    return out


SLIDERS = dict(side=6, bars=[("x", 2, 2), ("y", 3, 2), ("y", 0, 3), ("x", 0, 3), ("x", 3, 3), ("y", 4, 3),
                             ("y", 1, 2), ("y", 2, 2), ("x", 5, 2), ("y", 5, 2), ("y", 5, 2)])


def sizes_along(kit, axis):
    return [length if direction == axis else 1 for direction, _, length in kit["bars"]]


def blocks_of(kit, pitch, gap):
    return [tuple(F(s)*pitch-gap for s in pair)
            for pair in zip(sizes_along(kit, "x"), sizes_along(kit, "y"))]


def full_row(pitch):
    """All 11 bars at the first critical clearance, the seven upright ones side by side."""
    gap = F(pitch)/7
    blocks = blocks_of(SLIDERS, F(pitch), gap)
    places, across = [None]*11, F(0)
    for i, (direction, _, _) in enumerate(SLIDERS["bars"]):
        if direction == "y":
            places[i] = (across, F(0))
            across += blocks[i][0]
    low = max(b[1] for b, p in zip(blocks, places) if p)
    for pair in ((3, 4), (0, 8)):
        at = F(0)
        for i in pair:
            places[i] = (at, low)
            at += blocks[i][0]
        low += blocks[pair[0]][1]
    return gap, blocks, places


# ---- The shape of the position space of a few blocks ----------------------------

def ahead(signs, widths, room, pairs):
    """Is there a place along one axis for all blocks with the wanted left-right orders?"""
    n = len(widths)
    at = [F(0)]*n
    for _ in range(n+1):
        moved = False
        for s, (i, j) in zip(signs, pairs):
            if s:
                u, v = (i, j) if s > 0 else (j, i)
                if at[v] < at[u]+widths[u]:
                    at[v] = at[u]+widths[u]
                    moved = True
        if not moved:
            return all(a+w <= room for a, w in zip(at, widths))
    return False


def contact_complex(blocks, room):
    """Cells of a finite complex with the shape of the position space (Theorem 5).

    A cell picks for every pair one or more sides on which the pair is apart. It is present
    when all picked demands can be met together.
    """
    pairs = list(combinations(range(len(blocks)), 2))
    fits = [[s for s in product((0, 1, -1), repeat=len(pairs))
             if ahead(s, [b[a] for b in blocks], room[a], pairs)] for a in (0, 1)]
    return [tuple(zip(x, y)) for x in fits[0] for y in fits[1] if all(a or b for a, b in zip(x, y))]


def betti(cells):
    """Betti numbers modulo 2 of the complex."""
    cells = set(cells)
    level = {}
    for c in cells:
        level.setdefault(sum(1 for a, b in c if a and b), []).append(c)
    top, ranks = max(level, default=-1), {}
    for d in range(1, top+1):
        index = {c: i for i, c in enumerate(level[d-1])}
        pivots, rank = {}, 0
        for c in level[d]:
            column = 0
            for i, (a, b) in enumerate(c):
                if a and b:
                    for side in ((a, 0), (0, b)):
                        column ^= 1 << index[c[:i]+(side,)+c[i+1:]]
            while column:
                high = column.bit_length()
                if high not in pivots:
                    pivots[high] = column
                    rank += 1
                    break
                column ^= pivots[high]
        ranks[d] = rank
    return [len(level[d])-ranks.get(d, 0)-ranks.get(d+1, 0) for d in range(top+1)]


# ---- Flat plates that also turn ------------------------------------------------

def touching(p, q):
    """How two convex polygons touch: (separating normals, ends of the contact).

    Corners run counterclockwise. Normals point from p to q. Returns None when the insides
    overlap and ([], []) when the polygons are apart.
    """
    def sides(poly):
        return [(b[1]-a[1], a[0]-b[0]) for a, b in zip(poly, poly[1:]+poly[:1])]
    dot = lambda n, z: n[0]*z[0]+n[1]*z[1]
    found = []
    for n in sides(p)+[(-a, -b) for a, b in sides(q)]:
        gap = min(dot(n, z) for z in q)-max(dot(n, z) for z in p)
        if gap > 0:
            return [], []
        if gap == 0:
            found.append(n)
    if not found:
        return None
    n = found[0]
    level = max(dot(n, z) for z in p)
    along = (-n[1], n[0])
    ends = []
    for poly in (p, q):
        face = sorted((z for z in poly if dot(n, z) == level), key=lambda z: dot(along, z))
        ends.append((face[0], face[-1]))
    low = max((e[0] for e in ends), key=lambda z: dot(along, z))
    high = min((e[1] for e in ends), key=lambda z: dot(along, z))
    if dot(along, low) > dot(along, high):
        return [], []
    return found, [low] if low == high else [low, high]


def turning_rows(parts, fixed=()):
    """Rows of the linear test for flat parts that slide and turn.

    `parts` is a list of parts, each a list of convex polygons. The unknowns of a part are
    the speed of the origin of the plane, carried along by the part, and its turning speed.
    """
    bodies, out = [(i, p) for i, part in enumerate(parts) for p in part], []
    bodies += [(None, p) for p in fixed]
    for (i, p), (j, q) in combinations(bodies, 2):
        if i == j:
            continue
        hit = touching(p, q)
        if hit is None:
            return None
        for n in hit[0]:
            for z in hit[1]:
                row = [F(0)]*(3*len(parts))
                for k, sign in ((i, -1), (j, 1)):
                    if k is not None:
                        row[3*k] += sign*n[0]
                        row[3*k+1] += sign*n[1]
                        row[3*k+2] += sign*(n[1]*z[0]-n[0]*z[1])
                out.append(row)
    return out


def corner(half, short=F(0)):
    """A bar at 45 degrees in a right-angled bend between two aisles of width one.

    Its thickness is half times the square root of two. With short = 0 it is the longest bar
    that gets round, of length 2*sqrt(2) minus twice the thickness.
    """
    s, t = 2-2*F(half)-F(short), F(half)
    bar = [(F(0), s), (s, F(0)), (s+t, t), (t, s+t)]
    walls = [[(-1, -1), (0, -1), (0, 9), (-1, 9)], [(0, -1), (9, -1), (9, 0), (0, 0)],
             [(1, 1), (9, 1), (9, 9), (1, 9)]]
    return [[bar]], walls


# ---- Report ------------------------------------------------------------------------

def show(x):
    return str(x) if x.denominator == 1 else f"{x} ({float(x):.3f})"


def report(pitch, gap, upto):
    kit, room = SLIDERS, SLIDERS["side"]
    pitch, gap = F(pitch), F(gap)
    print(f"Sliders, {room} by {room} tray, {len(kit['bars'])} bars, pitch {pitch} mm, printed gap {show(gap)} mm")
    values = {}
    for axis, name in (("x", "across"), ("y", "down")):
        for g, found in row_values(sizes_along(kit, axis), room, pitch).items():
            values.setdefault(g, []).extend(f"{k} bars with {c} cells {name}" for k, c in found)
    upto = F(upto) if upto else pitch/3
    print("\nClearance in mm at which some row of bars exactly fills the tray:")
    for g in sorted(values):
        if g <= upto:
            print(f"  {show(g):18}", "; ".join(values[g]))
    first = min(g for g in values if g > 0)
    print(f"Between 0 and {show(first)} there is none.")
    print("The printed gap is", "inside" if gap < first else "NOT inside", "the safe interval, nominal size included.")
    error = min(face_error(sizes_along(kit, a), room, pitch, gap) for a in "xy")
    print(f"Every printed face may be off by less than {show(error)} mm in any direction.")
    jam, blocks, places = full_row(pitch)
    touching_rows = contacts(blocks, pitch*room, places)
    answer, weights = opening([r for r, _ in touching_rows])
    print(f"\nAt {show(jam)} all bars fit with the seven upright bars in one row. Test: {answer}.")
    print("Balanced pushes:", ", ".join(f"{a}-{b}" for w, (_, (a, b, _)) in zip(weights, touching_rows) if w))


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--pitch", default="18")
    a.add_argument("--gap", default="1/2")
    a.add_argument("--upto", help="largest clearance to list, in mm")
    a.add_argument("--corner", metavar="T", help="bar of thickness T*sqrt(2) in a bend")
    o = a.parse_args()
    if o.corner:
        for short in (F(0), F(1, 100)):
            parts, walls = corner(F(o.corner), short)
            print(f"bar shorter by {float(short)*2**.5:.4f}:", *opening(turning_rows(parts, walls)))
    else:
        report(o.pitch, o.gap, o.upto)


if __name__ == "__main__":
    main()
