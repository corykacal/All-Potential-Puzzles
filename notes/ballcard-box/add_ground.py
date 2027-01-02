# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
from pathlib import Path
p = Path("lab/ball_card.py"); t = p.read_text(encoding="utf-8")
new = '''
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
                for i in range(max(math.ceil((p[0] - r) / e), 0), min(math.floor((p[1] + r) / e) + 1, nx)):
                    for j in range(max(math.ceil((p[2] - r) / e), 0), min(math.floor((p[3] + r) / e) + 1, ny)):
                        z = blocked(p, i * e, i * e, j * e, j * e, r)
                        if z:
                            c = i * ny + j
                            if part == 0:
                                low[c] = max(low[c], z[1])
                            elif part == 1:
                                top[c], under[c] = max(top[c], z[1]), min(under[c], z[0])
                            else:
                                roof[c] = min(roof[c], z[0])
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
                    s.lane[k] = "start" if x > b.xr and y < b.y(0) else name[rooms.at(x, y, z)]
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

'''
mark = "\n# ---------------------------------------------------------------- the puzzle on a card\n"
assert t.count(mark) == 1 and "class Ground" not in t
t = t.replace(mark, new + mark)
p.write_text(t, encoding="utf-8", newline="\n")
