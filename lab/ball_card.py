# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""Ball Card: one marble, one box, and a flat card of holes that is the table of moves.

The box has lower lanes from side to side and upper lanes from front to back. The card
lies between the two levels. A hole where upper lane i crosses lower lane j lets the
marble drop from lane i to lane j. At the end of lower lane j a ramp leads back up to
upper lane j. So the marble stands on one of n numbers, and a hole is a one-way move.

    py -3 -B lab/ball_card.py --moves "0>3 3>1 1>7" --out FOLDER      write the STL and SVG files

UNFINISHED. The meshes are closed surfaces and the files can be written. Missing: the check
of the finished geometry (separate lanes, drops, ramps, no way out for the marble), the
solver numbers, good cards and the note. Next step: read the STL files back and compute
which drops they allow.

Lengths inside the program are whole hundredths of a millimetre, so the layout is exact.
Heights in a mesh are quarters of that unit, because every ramp rises one in four.
"""
import argparse
import math
import struct
import sys
from collections import deque
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SLOPE = 4                      # a ramp rises 1 in SLOPE, which is 14.04 degrees


def units(mm):
    return int(round(mm * 100))


class Box:
    """Every length of one box. Lanes 0..n-1, x to the right, y to the back, z up from the floor."""

    def __init__(s, n=8, ball=8.0, gap=0.3, sheet=2.0, closed=False, hole=None):
        if not 5 <= n <= 16:
            raise ValueError("the number of lanes must be from 5 to 16")
        if not 5 <= ball <= 25 or not 0.1 <= gap <= 0.6 or not 1 <= sheet <= 4:
            raise ValueError("ball 5 to 25 mm, gap 0.1 to 0.6 mm, card 1 to 4 mm")
        s.n, s.closed = n, closed
        s.r = r = units(ball / 2)
        s.d = d = 2 * r
        s.g = g = units(gap)
        s.hole = d + 100 if hole is None else units(hole)
        s.floor = s.roof = s.outer = 200
        s.edge = 20                                   # from a hole to the wall on its side
        s.wide = r + g + 110 + d + 100 + s.edge       # upper lane: pass on one side, drop on the other
        s.wall = 140
        s.low, s.lowwall = d + 160, 160               # lower lane and the wall between two of them
        s.chan, s.chanwall = d + 140, 120             # ramps and the rows that lead back
        s.lap, s.rail = 100, 150
        s.side = s.lap + g + s.rail                   # between the lanes and the ramps
        s.h1 = d + 100                                # the card lies at this height
        s.sheet = units(sheet)
        s.top = s.h1 + s.sheet
        s.over = s.top + g + 10                       # lower edge of the walls in the lid, and ramp top
        s.ceil = s.top + d + 100
        s.sep = s.ceil - 20
        s.sill = r + 100                              # the start is higher than half a marble
        s.nr = n // 2                                 # lanes 0..nr-1 return on the right, the rest on the left
        s.nl = n - s.nr - (0 if closed else 1)
        s.nu = n if closed else n - 1                 # the last lane is the way out and has no upper lane
        run = SLOPE * s.over - s.lowwall
        few = min(s.nr, n - s.nr)
        s.step = max(s.low + s.lowwall, -(-run // few))
        cp = s.chan + s.chanwall
        s.xl = s.outer + s.nl * cp - s.chanwall
        s.gx0 = s.xl + s.side
        s.gx1 = s.gx0 + s.nu * (s.wide + s.wall) - s.wall
        s.xr = s.gx1 + s.side
        s.W = s.xr + s.nr * cp - s.chanwall + s.outer
        s.yf = s.outer + s.nl * cp - s.chanwall
        s.gy0 = s.yf + s.lowwall
        s.gy1 = s.gy0 + (n - 1) * s.step + s.low
        s.yb = s.gy1 + s.lowwall
        s.D = s.yb + s.nr * cp - s.chanwall + s.outer
        s.lug, s.tab = 900, 800
        s.pin = min(400, r + 100)
        k = s.nr + 1
        s.px = s.x(k) + (s.wide - s.chan - s.wall) // 2
        s.py = s.rowf(0)[0] + s.chan // 2

    def x(s, i):
        return s.gx0 + i * (s.wide + s.wall)

    def y(s, j):
        return s.gy0 + j * s.step

    def _nest(s, base, c, sign):
        a = base + sign * c * (s.chan + s.chanwall)
        return (a, a + s.chan) if sign > 0 else (a - s.chan, a)

    def colr(s, c):
        return s._nest(s.xr, c, 1)

    def coll(s, c):
        return s._nest(s.xl, c, -1)

    def rowb(s, c):
        return s._nest(s.yb, c, 1)

    def rowf(s, c):
        return s._nest(s.yf, c, -1)

    def right(s, k):
        """Lanes that return on the right enter their upper lane from the back."""
        return k < s.nr

    def centre(s, i, j):
        """Axis of the hole that leads from upper lane i to lower lane j."""
        half = s.hole // 2
        x = s.x(i) + (s.wide - s.edge - half if s.right(i) else s.edge + half)
        return x, s.y(j) + s.low // 2

    def size(s):
        """Width, depth with lugs, and height in millimetres."""
        return s.W / 100, (s.D + 2 * s.lug) / 100, (s.floor + s.ceil + s.roof) / 100

    def posts(s):
        """Lower left corners of the four screw posts."""
        u = s.lug
        return [(0, -u), (s.xr, s.y(0) - s.lowwall - u), (s.xl - u, s.D - s.outer - u), (s.W - u, s.D)]


def largest_ball(n, bed=220.0, **rest):
    """Largest ball in tenths of a millimetre whose box fits a square bed."""
    best = None
    for tenth in range(50, 251):
        if max(Box(n, tenth / 10, **rest).size()[:2]) <= bed:
            best = tenth / 10
    return best


# ---------------------------------------------------------------- meshes

def split(a, b, longest=3000, tie=240):
    """Cut a slit into pieces with ties between them."""
    m = max(1, -(-(b - a) // longest))
    cut = [a + (b - a) * k // m for k in range(m + 1)]
    return [(cut[k] + (tie // 2 if k else 0), cut[k + 1] - (tie // 2 if k < m - 1 else 0)) for k in range(m)]


def tray(b):
    """Painted heights of the lower part. Later rectangles cover earlier ones."""
    P, f = [], b.floor

    def put(x, y, z):
        P.append((x[0], x[1], y[0], y[1], tuple(f + v for v in z) if isinstance(z, tuple) else f + z))

    put((0, b.W), (0, b.D), b.ceil)
    put((b.outer, b.W - b.outer), (b.outer, b.D - b.outer), b.sep)
    put((b.xl, b.xr), (b.outer, b.D - b.outer), b.top)
    near, far = b.gx0 - b.lap - b.g, b.gx1 + b.lap + b.g
    put((near, far), (0, b.D - b.outer), b.h1)
    for j in range(b.n):
        y0 = b.y(j)
        lane = (y0, y0 + b.low)
        put((near, far), lane, 0)
        for i in range(b.nu):
            x = (b.x(i) + 100, b.x(i) + b.wide - 100)
            put(x, (y0 + 60, y0 + b.r - 60), -f)
            put(x, (y0 + b.r + 220, y0 + b.low - 60), -f)
        run, mark = SLOPE * b.over, SLOPE * b.top     # a ramp is cut where it passes the rail beside it
        if b.right(j):
            c = b.nr - 1 - j
            col, row = b.colr(c), b.rowb(c)
            put((far, col[1]), lane, 0)
            put(col, (lane[1], lane[1] + mark), (0, b.top))
            put(col, (lane[1] + mark, lane[1] + run), (b.top, b.over))
            if lane[1] + run < row[1]:
                put(col, (lane[1] + run, row[1]), b.over)
            put((far, col[1]), row, b.over)
        elif j < b.nu:
            c = j - b.nr
            col, row = b.coll(c), b.rowf(c)
            put((col[0], near), lane, 0)
            put(col, (y0 - mark, y0), (b.top, 0))
            put(col, (y0 - run, y0 - mark), (b.over, b.top))
            if row[0] < y0 - run:
                put(col, (row[0], y0 - run), b.over)
            put((col[0], near), row, b.over)
    back = b.y(b.n - 1)
    if b.closed:
        put((b.outer, b.xl), (back + b.low + b.lowwall, b.D - b.outer), 0)
    else:
        put((b.outer, near), (back, back + b.low), 0)
        put((b.outer, b.xl), (back, b.D - b.outer), 0)
    door = b.y(0) - b.lowwall
    put((b.xr, b.W - b.outer), (b.outer, door), b.sill)
    put(b.colr(b.nr - 1), (door, b.y(0)), b.sill)
    q = b.pin // 2
    put((b.px - q, b.px + q), (b.py - q, b.py + q), 0)
    for x, y in b.posts():
        put((x, x + b.lug), (y, y + b.lug), b.ceil)
        put((x + 320, x + 580), (y + 320, y + 580), b.ceil - 1200)
    return P


def lid(b):
    """Painted thickness of the upper part, seen from above and measured down from its top."""
    P, roof, deep = [], b.roof, b.roof + b.ceil - b.over

    def put(x, y, z):
        P.append((x[0], x[1], y[0], y[1], z))

    put((0, b.W), (0, b.D), roof)
    near, far = b.xl + 20, b.xr - 20
    put((near, far), (b.outer + 20, b.D - b.outer - 20), deep)
    put((b.gx0 - b.lap - b.g + 20, b.gx1 + b.lap + b.g - 20), (0, b.outer + 20), deep)
    slit = (b.wide - 340) // 2
    half = (b.chan - 400) // 2
    for i in range(b.nu):
        x0 = b.x(i)
        x1 = x0 + b.wide
        put((x0, x1), (b.gy0, b.gy1), roof)
        if b.right(i):
            row = b.rowb(b.nr - 1 - i)
            col = b.colr(b.nr - 1 - i)
            put((x0, x0 + b.chan), (b.gy1, row[1]), roof)
            put((x0, far), row, roof)
            ends, run = (b.xr + 100, col[1] - 200), (b.y(i) + 200, row[0] - 100)
            over = range(i, b.nu)
        else:
            row = b.rowf(i - b.nr)
            col = b.coll(i - b.nr)
            put((x1 - b.chan, x1), (row[0], b.gy0), roof)
            put((near, x1), row, roof)
            ends, run = (col[0] + 200, b.xl - 100), (row[1] + 100, b.y(i) + b.low - 200)
            over = range(0, i + 1)
        for a, z in split(b.gy0 + 100, b.gy1 - 100):
            put((x0 + 100, x0 + 100 + slit), (a, z), 0)
            put((x1 - 100 - slit, x1 - 100), (a, z), 0)
        mid = (row[0] + row[1]) // 2
        for k in over:
            put((b.x(k) + 100, b.x(k) + b.wide - 100), (mid - half, mid + half), 0)
        put(ends, (mid - half, mid + half), 0)
        mid = (col[0] + col[1]) // 2
        for a, z in split(*run):
            put((mid - half, mid + half), (a, z), 0)
    q = b.pin // 2
    put((b.px - q, b.px + q), (b.py - q, b.py + q), 0)
    door = b.y(0) - b.lowwall
    put((far, b.W), (0, door), 0)
    if not b.closed:
        put((0, near), (b.y(b.n - 1), b.D), 0)
    tongue = [((0, b.lug), (-b.lug, 0)), ((far, b.xr + b.lug), (door - b.lug, door)),
              ((b.xl - b.lug, near), (b.D - b.outer - b.lug, b.D)), ((b.W - b.lug, b.W), (b.D, b.D + b.lug))]
    for (x, y), corner in zip(tongue, b.posts()):
        put(x, y, roof)
        put((corner[0] + 280, corner[0] + 620), (corner[1] + 280, corner[1] + 620), 0)
    return P


def mesh(paint):
    """Closed triangle mesh of everything between the bed and a painted height map.

    A rectangle carries one height, or a pair of heights for its front and back edge.
    Every vertical line of the mesh is cut at each height that meets it, so no vertex
    lies in the middle of an edge."""
    xs = sorted({v for p in paint for v in p[:2]})
    ys = sorted({v for p in paint for v in p[2:4]})
    X, Y = {v: i for i, v in enumerate(xs)}, {v: i for i, v in enumerate(ys)}
    nx, ny = len(xs) - 1, len(ys) - 1
    lo = [[0] * (ny + 2) for _ in range(nx + 2)]      # one empty cell all around
    hi = [[0] * (ny + 2) for _ in range(nx + 2)]
    for x0, x1, y0, y1, z in paint:
        if isinstance(z, tuple) and abs(z[1] - z[0]) * SLOPE != y1 - y0:
            raise ValueError("a ramp with another slope")
        for j in range(Y[y0], Y[y1]):
            if isinstance(z, tuple):
                sign = 1 if z[1] > z[0] else -1
                a = 4 * z[0] + sign * (ys[j] - y0) * 4 // SLOPE
                c = 4 * z[0] + sign * (ys[j + 1] - y0) * 4 // SLOPE
            else:
                a = c = 4 * z
            for i in range(X[x0], X[x1]):
                lo[i + 1][j + 1], hi[i + 1][j + 1] = a, c
    T = []

    def level(i, j):
        return {hi[i][j], hi[i + 1][j], lo[i][j + 1], lo[i + 1][j + 1]}

    def wall(p, q, lp, lq, a0, b0, a1, b1, flip):
        up = [v for v in sorted(lp) if min(a0, b0) <= v <= max(a0, b0)]
        uq = [v for v in sorted(lq) if min(a1, b1) <= v <= max(a1, b1)]
        tri = [((*p, up[0]), (*q, uq[k]), (*q, uq[k + 1])) for k in range(len(uq) - 1)]
        tri += [((*p, up[k]), (*q, uq[-1]), (*p, up[k + 1])) for k in range(len(up) - 1)]
        T.extend((t[0], t[2], t[1]) if flip else t for t in tri)

    for i in range(1, nx + 1):
        for j in range(1, ny + 1):
            a, c = lo[i][j], hi[i][j]
            if a or c:
                x0, x1, y0, y1 = xs[i - 1], xs[i], ys[j - 1], ys[j]
                T.append(((x0, y0, a), (x1, y0, a), (x1, y1, c)))
                T.append(((x0, y0, a), (x1, y1, c), (x0, y1, c)))
                T.append(((x0, y0, 0), (x1, y1, 0), (x1, y0, 0)))
                T.append(((x0, y0, 0), (x0, y1, 0), (x1, y1, 0)))
    for i in range(nx + 1):
        for j in range(ny + 1):
            p = (xs[i], ys[j])
            if i < nx:                                # wall across y at ys[j]
                a, c = hi[i + 1][j], lo[i + 1][j + 1]
                if a != c:
                    wall(p, (xs[i + 1], ys[j]), level(i, j), level(i + 1, j), a, c, a, c, a > c)
            if j < ny:                                # wall across x at xs[i]
                a0, a1, b0, b1 = lo[i][j + 1], hi[i][j + 1], lo[i + 1][j + 1], hi[i + 1][j + 1]
                if (a0, a1) != (b0, b1):
                    if (a0 - b0) * (a1 - b1) < 0:
                        raise ValueError("a ramp crosses the top of its neighbour")
                    wall(p, (xs[i], ys[j + 1]), level(i, j), level(i, j + 1), a0, b0, a1, b1, a0 + a1 < b0 + b1)
    return T


def circle(cx, cy, radius, sides=32):
    """Polygon around a circle, so the free width is the full diameter."""
    R = radius / math.cos(math.pi / sides)
    return [(cx + round(R * math.cos(2 * math.pi * k / sides)), cy + round(R * math.sin(2 * math.pi * k / sides)))
            for k in range(sides)]


def sheet_cells(b, moves):
    """The card as rows of rectangles. A cell is (x0, x1, axis of its hole or None)."""
    kx0, kx1, ky1 = b.gx0 - b.lap, b.gx1 + b.lap, b.D - b.outer - b.g
    cuts = [kx0] + [b.x(i) - b.wall // 2 for i in range(1, b.nu)] + [kx1]
    mid = b.nu // 2
    q = b.pin // 2
    gap = b.step - b.low
    lines = [b.y(0) - b.lowwall // 2] + [b.y(j) - gap // 2 for j in range(1, b.n)] + [b.gy1 + b.lowwall // 2]
    rows = [(-b.tab, 0, [(cuts[mid - 1], cuts[mid + 1], None)]),
            (0, b.py - q, [(kx0, kx1, None)]),
            (b.py - q, b.py + q, [(kx0, b.px - q, None), (b.px + q, kx1, None)]),
            (b.py + q, lines[0], [(kx0, kx1, None)])]
    for j in range(b.n):
        rows.append((lines[j], lines[j + 1], [(cuts[i], cuts[i + 1], b.centre(i, j) if (i, j) in moves else None)
                                              for i in range(b.nu)]))
    rows.append((lines[-1], ky1, [(kx0, kx1, None)]))
    return rows


def sheet_triangles(b, moves):
    """Flat triangles that fill the card once."""
    rows, T = sheet_cells(b, moves), []
    ends = [sorted({v for c in row[2] for v in c[:2]}) for row in rows]
    for k, (y0, y1, cells) in enumerate(rows):
        for x0, x1, axis in cells:
            below = [v for v in (ends[k - 1] if k else []) if x0 < v < x1]
            above = [v for v in (ends[k + 1] if k + 1 < len(rows) else []) if x0 < v < x1]
            sides = [[(x0, y0)] + [(v, y0) for v in below] + [(x1, y0)], [(x1, y0), (x1, y1)],
                     [(x1, y1)] + [(v, y1) for v in reversed(above)] + [(x0, y1)], [(x0, y1), (x0, y0)]]
            if axis is None:
                if not below and not above:
                    T += [((x0, y0), (x1, y0), (x1, y1)), ((x0, y0), (x1, y1), (x0, y1))]
                else:
                    m = ((x0 + x1) // 2, (y0 + y1) // 2)
                    T += [(m, s[i], s[i + 1]) for s in sides for i in range(len(s) - 1)]
                continue
            ring = circle(*axis, b.hole / 2)
            corner = [(x1, y1), (x0, y1), (x0, y0), (x1, y0)]
            m = len(ring)
            for i in range(m):
                T.append((ring[i], corner[i * 4 // m], ring[(i + 1) % m]))
            for quarter, s in enumerate([sides[1], sides[2], sides[3], sides[0]]):
                T += [(ring[quarter * m // 4], s[i], s[i + 1]) for i in range(len(s) - 1)]
    return T


def extrude(T, height):
    """Plate over flat triangles. Its sides stand on the edges that belong to one triangle."""
    z, out = 4 * height, []
    for a, c, e in T:
        out.append(((*a, z), (*c, z), (*e, z)))
        out.append(((*a, 0), (*e, 0), (*c, 0)))
    directed = {(t[i], t[(i + 1) % 3]) for t in T for i in range(3)}
    for p, q in sorted(directed):
        if (q, p) not in directed:
            out.append(((*p, 0), (*q, 0), (*q, z)))
            out.append(((*p, 0), (*q, z), (*p, z)))
    return out


def key_paint(b):
    """Flat T that goes down through the lid, the card and the tray."""
    w, long = b.pin - 50, b.roof + b.ceil - 300
    return [(-w // 2 - 400, w - w // 2 + 400, 0, 600, w), (-w // 2, w - w // 2, 600, 600 + long, w)]


def parts(b, moves):
    """Every mesh in its printing position, flat side down."""
    turned = [(b.W - x1, b.W - x0, y0, y1, z) for x0, x1, y0, y1, z in lid(b)]
    return {"tray": mesh(tray(b)), "lid": mesh(turned), "key": mesh(key_paint(b)),
            "card": extrude(sheet_triangles(b, set(moves)), b.sheet)}


def stl_bytes(T, name):
    out = bytearray(("ball card " + name).encode().ljust(80, b" "))
    out += struct.pack("<I", len(T))
    for t in T:
        p = [(x / 100, y / 100, z / 400) for x, y, z in t]
        u = [p[1][k] - p[0][k] for k in range(3)]
        v = [p[2][k] - p[0][k] for k in range(3)]
        m = (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
        size = math.sqrt(sum(c * c for c in m))
        out += struct.pack("<12fH", *(c / size for c in m), *p[0], *p[1], *p[2], 0)
    return bytes(out)


def svg_text(b, moves):
    """The card at full size for a laser, a knife or a paper pattern. Units are millimetres."""
    kx0, kx1, ky1 = b.gx0 - b.lap, b.gx1 + b.lap, b.D - b.outer - b.g
    _, _, [(t0, t1, _)] = sheet_cells(b, set())[0]
    q = b.pin // 2
    px = lambda x: "%.2f" % ((x - kx0 + 200) / 100)
    py = lambda y: "%.2f" % ((ky1 - y + 200) / 100)
    w, h = (kx1 - kx0 + 400) / 100, (ky1 + b.tab + 400) / 100
    outline = [(kx0, ky1), (kx1, ky1), (kx1, 0), (t1, 0), (t1, -b.tab), (t0, -b.tab), (t0, 0), (kx0, 0)]
    lines = ['<svg xmlns="http://www.w3.org/2000/svg" width="%.2fmm" height="%.2fmm" viewBox="0 0 %.2f %.2f">' % (w, h, w, h),
             '<g fill="none" stroke="#000" stroke-width="0.1">',
             '<path d="M%sZ"/>' % "L".join(px(x) + " " + py(y) for x, y in outline),
             '<rect x="%s" y="%s" width="%.2f" height="%.2f"/>' % (px(b.px - q), py(b.py + q), b.pin / 100, b.pin / 100)]
    for i, j in sorted(moves):
        x, y = b.centre(i, j)
        lines.append('<circle cx="%s" cy="%s" r="%.2f"/>' % (px(x), py(y), b.hole / 200))
    return "\n".join(lines + ["</g>", "</svg>", ""])


def write(b, moves, folder, name="card", bed=220.0):
    """Write the four meshes and the drawing. The folder must lie outside this repository."""
    moves = check_moves(b, moves)
    folder = Path(folder).resolve()
    if folder == ROOT or ROOT in folder.parents:
        raise ValueError("choose a folder outside the repository")
    if max(b.size()[:2]) > bed:
        raise ValueError("the box is %.1f x %.1f mm and the bed is %.0f mm. The largest ball for %d lanes is %s mm"
                         % (*b.size()[:2], bed, b.n, largest_ball(b.n, bed, closed=b.closed)))
    folder.mkdir(parents=True, exist_ok=True)
    made = []
    for part, T in parts(b, moves).items():
        path = folder / ((name if part == "card" else part) + ".stl")
        path.write_bytes(stl_bytes(T, part))
        made.append(path)
    path = folder / (name + ".svg")
    path.write_text(svg_text(b, moves), encoding="utf-8", newline="\n")
    return made + [path]


# ---------------------------------------------------------------- the finished geometry
#
# From here on only the written STL files count. A part is cut into convex pieces, and the
# ball is replaced by its centre, which must keep the distance r from every piece.
# A piece is (x0, x1, y0, y1, z0, height at y0, height at y1, triangle or None).

def read_stl(data):
    """Triangles of a binary STL file in whole units."""
    count = struct.unpack_from("<I", data, 80)[0]
    if len(data) != 84 + 50 * count:
        raise ValueError("not a binary STL file")
    v = [struct.unpack_from("<9f", data, 96 + 50 * k) for k in range(count)]
    return [tuple((round(w[i] * 100), round(w[i + 1] * 100), round(w[i + 2] * 400)) for i in (0, 3, 6)) for w in v]


def closed_volume(T):
    """Volume of a closed surface in cubic millimetres. Every edge must meet its reverse exactly once."""
    edges = {(t[k], t[(k + 1) % 3]) for t in T for k in range(3)}
    if len(edges) != 3 * len(T) or any((q, p) not in edges for p, q in edges):
        raise ValueError("the surface is not closed")
    six = sum(a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
              + a[2] * (b[0] * c[1] - b[1] * c[0]) for a, b, c in T)
    if six <= 0:
        raise ValueError("the surface is inside out")
    return six / 6 / 4e6


def pieces(T):
    """Convex pieces of a part that stands on the bed. Each one reaches from the bed to its top."""
    groups, area = {}, 0
    for t in T:
        (ax, ay, az), (bx, by, bz), (cx, cy, cz) = t
        turn = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
        if turn < 0 and (az or bz or cz):
            raise ValueError("a face that hangs over the bed")
        area += turn
        if turn > 0:
            xs, ys = (ax, bx, cx), (ay, by, cy)
            groups.setdefault((min(xs), max(xs), min(ys), max(ys)), []).append((turn, t))
    if area:
        raise ValueError("top and bottom differ")
    flat, out = [], []
    for (x0, x1, y0, y1), found in groups.items():
        front = {v[2] for _, t in found for v in t if v[1] == y0}
        back = {v[2] for _, t in found for v in t if v[1] == y1}
        whole = sum(turn for turn, _ in found) == 2 * (x1 - x0) * (y1 - y0)
        if len(found) == 2 and whole and len(front) == len(back) == 1:
            flat.append([x0, x1, y0, y1, front.pop(), back.pop()])
            continue
        for _, t in found:
            if len({v[2] for v in t}) != 1:
                raise ValueError("a sloping triangle")
            out.append((x0, x1, y0, y1, 0, t[0][2] / 4, t[0][2] / 4, tuple(v[:2] for v in t)))
    for axis in (0, 2):                               # join equal neighbours, first in x and then in y
        flat.sort(key=lambda c: (c[2], c[3], c[4], c[5], c[0]) if axis == 0 else (c[0], c[1], c[2]))
        joined = []
        for c in flat:
            o = joined[-1] if joined else None
            if o and axis == 0 and o[1] == c[0] and o[2:] == c[2:]:
                o[1] = c[1]
            elif (o and axis == 2 and o[:2] == c[:2] and o[3] == c[2] and o[5] == c[4]
                  and (o[5] - o[4]) * (c[3] - c[2]) == (c[5] - c[4]) * (o[3] - o[2])):
                o[3], o[5] = c[3], c[5]
            else:
                joined.append(c)
        flat = joined
    return out + [(c[0], c[1], c[2], c[3], 0, c[4] / 4, c[5] / 4, None) for c in flat]


def assemble(b, files, shift=0):
    """Pieces of tray, lid and card where they lie in the closed box."""
    tray = [(*p[:4], -b.floor, p[5] - b.floor, p[6] - b.floor, p[7]) for p in pieces(files["tray"])]
    high = b.ceil + b.roof
    lid = [(b.W - p[1], b.W - p[0], p[2], p[3], high - p[5], high, high, None) for p in pieces(files["lid"])]
    card = [(p[0], p[1], p[2] + shift, p[3] + shift, b.h1, b.h1 + p[5], b.h1 + p[6],
             p[7] and tuple((x, y + shift) for x, y in p[7])) for p in pieces(files["card"])]
    return tray, lid, card


def fit(b, tray, lid, card):
    """The parts touch without sharing space, and the key passes through lid and card into the tray."""
    def over(p, q):
        return p[0] < q[1] and q[0] < p[1] and p[2] < q[3] and q[2] < p[3]

    for p in tray:
        top = max(p[5:7])
        if any(top > q[4] and over(p, q) for q in lid) or (top > b.h1 and any(over(p, q) for q in card)):
            return False
    if any(q[4] < b.top and any(over(p, q) for p in card) for q in lid):
        return False
    w = (b.pin - 50) // 2
    key = (b.px - w, b.px + w, b.py - w, b.py + w)
    return not any(over(p, key) for p in lid + card) and not any(over(p, key) and max(p[5:7]) > 0 for p in tray)


def apart(poly, u, v):
    """Squared distance from a point to a convex polygon that runs counterclockwise."""
    best, inside = math.inf, True
    for k in range(len(poly)):
        (a, b), (c, d) = poly[k - 1], poly[k]
        ex, ey = c - a, d - b
        if ex * (v - b) < ey * (u - a):
            inside = False
            t = min(max((ex * (u - a) + ey * (v - b)) / (ex * ex + ey * ey), 0), 1)
            best = min(best, (a + t * ex - u) ** 2 + (b + t * ey - v) ** 2)
    return 0.0 if inside else best


def blocked(p, xa, xb, ya, yb, r):
    """Heights at which a centre anywhere over this rectangle is closer than r to the piece p.

    The points closer than r to a convex piece form a convex set, so the corners decide."""
    x0, x1, y0, y1, z0, za, zc, tri = p
    if tri:
        m = max(apart(tri, x, y) for x in {xa, xb} for y in {ya, yb})
        if m >= r * r:
            return None
        w = math.sqrt(r * r - m)
        return z0 - w, za + w
    dx, dy = max(x0 - xa, xb - x1, 0), max(y0 - ya, yb - y1, 0)
    q = r * r - dx * dx
    if q <= dy * dy:
        return None
    w = math.sqrt(q - dy * dy)
    if za == zc:
        return z0 - w, za + w
    s, high = (zc - za) / (y1 - y0), math.inf
    lean = math.sqrt(q) * s / math.sqrt(1 + s * s)
    for y in (ya, yb):
        f = min(max(y + lean, y0), y1)
        high = min(high, za + s * (f - y0) + math.sqrt(max(q - (y - f) ** 2, 0)))
    return z0 - w, high


class Rooms:
    """Places the centre of the ball may reach at all, from above: nothing reachable is missed.

    The space is cut into square columns. A height in a column is closed only if every point
    of the column at that height is too close to one piece. What is left is joined with every
    neighbour it touches. Two cuts are kept apart: the middle of the card and the start door."""

    def __init__(s, b, tray, lid, card, a=None):
        s.b, r = b, b.r
        s.a = a = a or r / 4
        out = r + 2 * a
        s.X0, s.Y0 = -out, b.y(0) - a * math.ceil((b.y(0) + b.lug + out) / a)
        s.nx, s.ny = math.ceil((b.W + 2 * out) / a), math.ceil((b.D + b.lug + out - s.Y0) / a)
        s.low, s.high = -b.floor - out, b.ceil + b.roof + out
        found = [[] for _ in range(s.nx * s.ny)]
        for p in tray + lid + card:
            i0, i1 = math.ceil((p[0] - r - s.X0) / a), math.floor((p[1] + r - s.X0) / a)
            j0, j1 = math.ceil((p[2] - r - s.Y0) / a), math.floor((p[3] + r - s.Y0) / a)
            for i in range(max(i0, 0), min(i1, s.nx)):
                xa = s.X0 + i * a
                for j in range(max(j0, 0), min(j1, s.ny)):
                    ya = s.Y0 + j * a
                    z = blocked(p, xa, xa + a, ya, ya + a, r)
                    if z:
                        found[i * s.ny + j].append(z)
        s.free, s.first, s.up, s.cut = [], [], [], []
        mid = b.h1 + b.sheet / 2
        kx0, kx1, ky1 = b.gx0 - b.lap, b.gx1 + b.lap, b.D - b.outer - b.g
        for c, spans in enumerate(found):
            s.first.append(len(s.free))
            x, y, at = s.X0 + (c // s.ny + 0.5) * a, s.Y0 + (c % s.ny + 0.5) * a, s.low
            inside = kx0 < x < kx1 and 0 < y < ky1
            for z0, z1 in sorted(spans) + [(s.high, s.high)]:
                if z0 > at:
                    if inside and at < mid < z0:
                        s.cut.append((len(s.free) + 1, len(s.free)))
                        s.free += [(at, mid - 0.01), (mid + 0.01, z0)]
                    else:
                        s.free.append((at, z0))
                at = max(at, z1)
        s.first.append(len(s.free))
        s.up = list(range(len(s.free)))
        door, wall = round((b.y(0) - s.Y0) / a), b.xr - r
        s.door = set()
        for i in range(s.nx):
            for j in range(s.ny):
                c = i * s.ny + j
                if i + 1 < s.nx:
                    s._join(c, c + s.ny, None)
                if j + 1 < s.ny:
                    s._join(c, c + 1, s.door if j + 1 == door and s.X0 + (i + 1) * a > wall else None)
        s.door = {(s.root(p), s.root(q)) for p, q in s.door if s.root(p) != s.root(q)}
        s.holes = {(s.root(p), s.root(q)) for p, q in s.cut}

    def root(s, k):
        while s.up[k] != k:
            s.up[k] = s.up[s.up[k]]
            k = s.up[k]
        return k

    def _join(s, c, d, keep):
        for p in range(s.first[c], s.first[c + 1]):
            for q in range(s.first[d], s.first[d + 1]):
                if s.free[p][0] <= s.free[q][1] and s.free[q][0] <= s.free[p][1]:
                    if keep is not None:
                        keep.add((p, q))
                    else:
                        s.up[s.root(p)] = s.root(q)

    def at(s, x, y, z):
        """Room of a point, or None if the point is closed."""
        c = math.floor((x - s.X0) / s.a) * s.ny + math.floor((y - s.Y0) / s.a)
        for k in range(s.first[c], s.first[c + 1]):
            if s.free[k][0] - 0.01 <= z <= s.free[k][1] + 0.01:
                return s.root(k)
        return None

    def lanes(s):
        """Room of every lane, found below and above the card, and the room outside the box."""
        b, mid = s.b, (s.b.gy0 + s.b.gy1) / 2
        below = [s.at((b.gx0 + b.gx1) / 2, b.y(j) + b.low / 2, b.r + 10) for j in range(b.n)]
        above = [s.at(b.x(i) + b.r + 20 if b.right(i) else b.x(i) + b.wide - b.r - 20, mid, b.top + b.r + 20)
                 for i in range(b.nu)]
        return below, above, s.root(0)

    def table(s):
        """The moves that the finished parts allow. Raises an error if two lanes meet or the ball can leave."""
        b = s.b
        below, above, outside = s.lanes()
        if None in below + above or len(set(below)) != b.n:
            raise ValueError("two lanes are joined")
        if above != below[:b.nu]:
            raise ValueError("a ramp leads to a wrong lane")
        if [k for k in range(b.n) if below[k] == outside] != ([] if b.closed else [b.n - 1]):
            raise ValueError("the marble can leave from a wrong lane")
        if s.door != {(outside, below[0])}:
            raise ValueError("the start door does not lead to lane 0 alone")
        name = {room: k for k, room in enumerate(below)}
        return {(name.get(p), name.get(q)) for p, q in s.holes}


def paths(b, moves):
    """Straight paths of the centre: the way in, every lane with its ramp, and every drop."""
    r, door = b.r, b.y(0) - b.lowwall
    deep, high, bend = r + 50, b.top + r + 50, (r + 30) * math.sqrt(1 + 1 / SLOPE ** 2)
    land = (b.over + b.ceil) / 2
    out = {}
    for k in range(b.n):
        y = b.y(k) + b.low / 2
        ends = [b.centre(i, k)[0] for i in range(b.nu) if i != k]
        start = (min(ends) if b.right(k) else max(ends), y, deep)
        if k == b.nu:
            x = (b.outer + b.xl) / 2
            out["lane %d" % k] = [start, (x, y, deep), (x, (y + b.D) / 2, deep), (x, (y + b.D) / 2, b.ceil + 2 * b.d)]
            continue
        s = 1 if b.right(k) else -1
        col, row = (b.colr(b.nr - 1 - k), b.rowb(b.nr - 1 - k)) if s > 0 else (b.coll(k - b.nr), b.rowf(k - b.nr))
        x, back = sum(col) / 2, sum(row) / 2
        foot = b.y(k) + (b.low if s > 0 else 0)
        rise = [(x, foot + s * SLOPE * (z - bend), z) for z in (deep, land)]
        side = b.x(k) + (r + 70 if s > 0 else b.wide - r - 70)
        far = (b.gy0 + r + 50) if s > 0 else (b.gy1 - r - 50)
        out["lane %d" % k] = [start, (x, y, deep), *rise, (x, back, land), (side, back, land),
                              (side, b.gy1 if s > 0 else b.gy0, land), (side, far, high)]
        for i, j in moves:
            if i == k:
                cx, cy = b.centre(i, j)
                out["drop %d>%d" % (i, j)] = [(side, cy, high), (cx, cy, high), (cx, cy, deep)]
    x = sum(b.colr(b.nr - 1)) / 2
    sill = b.sill + r + 50
    out["way in"] = [(x, door / 2, b.ceil + 2 * b.d), (x, door / 2, sill), (x, b.y(0) + b.low / 2, sill),
                     (x, b.y(0) + b.low / 2, deep)]
    return out


def distance(p, x, y, z):
    """From a point to a convex piece."""
    x0, x1, y0, y1, z0, za, zc, tri = p
    if tri:
        return math.sqrt(apart(tri, x, y) + max(z0 - z, z - za, 0) ** 2)
    dx = max(x0 - x, x - x1, 0)
    if za != zc:
        return math.sqrt(dx * dx + apart([(y0, z0), (y1, z0), (y1, zc), (y0, za)], y, z))
    return math.sqrt(dx * dx + max(y0 - y, y - y1, 0) ** 2 + max(z0 - z, z - za, 0) ** 2)


def room_to_spare(b, solid, path):
    """Least distance from the surface of the ball to any piece along a path, in units.

    Along a straight line the distance to a convex piece is a convex function."""
    best = 200.0
    for A, B in zip(path, path[1:]):
        box = [(min(u, v), max(u, v)) for u, v in zip(A, B)]
        for p in solid:
            near = ((box[0][0], box[0][1], p[0], p[1]), (box[1][0], box[1][1], p[2], p[3]),
                    (box[2][0], box[2][1], p[4], max(p[5:7])))
            if sum(max(c - v, u - d, 0) ** 2 for u, v, c, d in near) >= (b.r + best) ** 2:
                continue
            at = lambda t: distance(p, *(u + t * (v - u) for u, v in zip(A, B)))
            t0, t1 = 0.0, 1.0
            for _ in range(60):
                u, v = t0 + (t1 - t0) / 3, t1 - (t1 - t0) / 3
                t0, t1 = (t0, v) if at(u) <= at(v) else (u, t1)
            best = min(best, at(t0) - b.r, at(0) - b.r, at(1) - b.r)
    return best


class Ground:
    """Where the ball can rest: the lowest height of its centre on a grid, above and below the card."""

    def __init__(s, b, tray, lid, card, rooms):
        s.b, r = b, b.r
        s.e = e = r / 8
        s.ny, nx = ny, _ = int(b.D / e), int(b.W / e)
        size = nx * ny
        low, top, under, roof = [-math.inf] * size, [-math.inf] * size, [math.inf] * size, [math.inf] * size
        for part, group in enumerate((tray, card, lid)):
            for p in group:
                js = range(max(math.ceil((p[2] - r) / e), 0), min(math.floor((p[3] + r) / e) + 1, ny))
                known = {}
                for i in range(max(math.ceil((p[0] - r) / e), 0), min(math.floor((p[1] + r) / e) + 1, nx)):
                    dx = max(p[0] - i * e, i * e - p[1], 0)
                    at = None if p[7] else known.get(dx)
                    if at is None:
                        at = [(j, *z) for j in js for z in [blocked(p, i * e, i * e, j * e, j * e, r)] if z]
                        known[dx] = at
                    for j, lo, hi in at:
                        c = i * ny + j
                        if part == 0:
                            if hi > low[c]:
                                low[c] = hi
                        elif part == 1:
                            if hi > top[c]:
                                top[c] = hi
                            if lo < under[c]:
                                under[c] = lo
                        elif lo < roof[c]:
                            roof[c] = lo
        below, _, _ = rooms.lanes()
        name = {room: k for k, room in enumerate(below)}
        s.z, s.lane = {}, {}
        for c in range(size):
            x, y = (c // ny) * e, (c % ny) * e
            two = top[c] > low[c]
            for level, z, limit in ((0, low[c], min(roof[c], under[c]) if two else roof[c]), (1, top[c], roof[c])):
                if level <= two and -math.inf < z <= min(limit, b.ceil):
                    k = (c, level, two)
                    s.z[k] = z
                    s.lane[k] = "start" if x > b.xr and y < b.y(0) + r and z > b.sill else name[rooms.at(x, y, z)]
        s.near = {}
        for k in s.z:
            c, level, two = k
            out = []
            for di, dj in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)):
                d = c + di * ny + dj
                for q in ((d, 0, False), (d, 0, True), (d, 1, True)):
                    if q in s.z and (q[1] == level or not (q[2] and two)):
                        out.append((q, (s.z[q] - s.z[k]) / (e * math.hypot(di, dj))))
            s.near[k] = out

    def steps(s, tilt):
        """Steps a slow ball can be made to take when the box leans at most this many degrees.

        Where the ground falls more steeply than that, the ball only follows the steepest way down."""
        t = math.tan(math.radians(tilt))
        out = {}
        for k, near in s.near.items():
            least = min((g for _, g in near), default=0)
            out[k] = [q for q, g in near if (g == least if least < -t else g <= t)]
        return out, {k for k, near in s.near.items() if min((g for _, g in near), default=0) < -t}

    def closest(s, lane, x, y, level):
        ny = s.ny
        return min((k for k in s.z if s.lane[k] == lane and k[1] == level),
                   key=lambda k: ((k[0] // ny) * s.e - x) ** 2 + ((k[0] % ny) * s.e - y) ** 2)

    def steer(s, tilt):
        """What the player can do in every lane: (lanes where the ball can be stuck, drops, lanes it can pass)."""
        b = s.b
        steps, falls = s.steps(tilt)
        back = {}
        for k, out in steps.items():
            for q in out:
                back.setdefault(q, []).append(k)

        def flood(start, edges, keep):
            seen, todo = {start}, [start]
            while todo:
                for q in edges.get(todo.pop(), ()):
                    if q not in seen and keep(q):
                        seen.add(q)
                        todo.append(q)
            return seen

        stuck, drops, passed = set(), set(), set()
        for k in range(b.n):
            mine = [p for p in s.z if s.lane[p] == k]
            if k < b.nu:
                side = b.x(k) + (b.r + 70 if b.right(k) else b.wide - b.r - 70)
                ends = [b.gy1 - b.r - 50, b.gy0 + b.r + 50]
                entry, far = [s.closest(k, side, y, 1) for y in (ends if b.right(k) else ends[::-1])]
            else:
                entry = far = s.closest(k, (b.outer + b.xl) / 2, (b.y(k) + b.D) / 2, 0)
            home = flood(entry, back, lambda q: s.lane[q] == k)
            for p in mine:
                while p in falls and p not in home and s.lane[p] == k:
                    p = steps[p][0]
                if p not in home and s.lane[p] == k:
                    stuck.add(k)
            safe = flood(entry, steps, lambda q: s.lane[q] == k and q not in falls)
            if far in safe:
                passed.add(k)
            for p in flood(entry, steps, lambda q: s.lane[q] == k):
                drops |= {(k, s.lane[q]) for q in steps[p] if s.lane[q] != k}
        return stuck, drops, passed

    def crossings(s):
        """Least tilt in degrees at which a slow ball could go from one lane straight to another."""
        out = {}
        for k, near in s.near.items():
            for q, g in near:
                if s.lane[q] != s.lane[k]:
                    m = (s.lane[k], s.lane[q])
                    out[m] = min(out.get(m, math.inf), g)
        return {m: max(math.degrees(math.atan(g)), 0) for m, g in out.items()}


# ---------------------------------------------------------------- the puzzle on a card

def read_moves(text):
    """Read moves such as 0>3 3>1, separated by spaces or commas."""
    out = []
    for word in text.replace(",", " ").split():
        i, j = word.split(">")
        out.append((int(i), int(j)))
    return out


def show_moves(moves):
    return " ".join("%d>%d" % m for m in sorted(moves))


def check_moves(b, moves):
    moves = set(moves)
    for i, j in moves:
        if not (0 <= i < b.nu and 0 <= j < b.n and i != j):
            raise ValueError("no hole can make the move %d>%d in this box" % (i, j))
    return moves


def distances(n, moves, goal):
    """Least number of drops from each lane to the goal. Lanes without a way are left out."""
    back = {}
    for i, j in moves:
        back.setdefault(j, []).append(i)
    dist, todo = {goal: 0}, deque([goal])
    while todo:
        j = todo.popleft()
        for i in back.get(j, ()):
            if i not in dist:
                dist[i] = dist[j] + 1
                todo.append(i)
    return dist


def main(argv=None):
    ap = argparse.ArgumentParser(description="One marble, one box and a card of holes.")
    ap.add_argument("--n", type=int, default=8, help="number of lanes")
    ap.add_argument("--ball", type=float, default=8.0, help="diameter of the largest marble in mm")
    ap.add_argument("--gap", type=float, default=0.3, help="gap between printed parts in mm")
    ap.add_argument("--sheet", type=float, default=2.0, help="thickness of the card in mm")
    ap.add_argument("--bed", type=float, default=220.0, help="side of the print bed in mm")
    ap.add_argument("--closed", action="store_true", help="give the last lane a ramp too, with no way out")
    ap.add_argument("--moves", help='holes, for example "0>3 3>1 1>7"')
    ap.add_argument("--out", help="folder for the files, outside the repository")
    a = ap.parse_args(argv)
    b = Box(a.n, a.ball, a.gap, a.sheet, a.closed)
    print("box %.1f x %.1f x %.1f mm with lugs, %d lanes, marble %.2f mm" % (*b.size(), b.n, b.d / 100))
    moves = read_moves(a.moves or "")
    if a.out:
        for path in write(b, moves, a.out, bed=a.bed):
            print("wrote", path)


if __name__ == "__main__":
    sys.exit(main())
