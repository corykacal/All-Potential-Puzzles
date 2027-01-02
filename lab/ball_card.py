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
