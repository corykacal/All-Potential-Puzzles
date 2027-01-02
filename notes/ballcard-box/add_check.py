# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
from pathlib import Path
p = Path("lab/ball_card.py"); t = p.read_text(encoding="utf-8")
new = '''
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
                        s.free += [(at, mid), (mid, z0)]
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
        s.door = {(s.root(p), s.root(q)) for p, q in s.door}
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

'''
mark = "\n# ---------------------------------------------------------------- the puzzle on a card\n"
assert t.count(mark) == 1 and "def read_stl" not in t
t = t.replace(mark, new + mark)
p.write_text(t, encoding="utf-8", newline="\n")
