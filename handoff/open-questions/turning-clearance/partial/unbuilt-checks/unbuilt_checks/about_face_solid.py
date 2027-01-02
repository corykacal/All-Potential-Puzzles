"""About Face as solids: does the real bar run the whole route, can a foot slip out.

Run: python about_face_solid.py        (about two minutes)
"""
import sys
from common import *
import about_face_rule as R

D = R.D; TOP = 8.0; FLOOR = 1.6; FOOT = 1.8            # heights: plate top, groove floor, underside of a foot
NECK, BIG, SMALL = 2.5, 6.0, 5.0                         # radii


def profile(c, grow=0.0):
    """Half width of the groove at each height, c = clearance per side."""
    lip, wide = NECK + c + grow, BIG + c + grow
    a = FOOT + 0.8 + c; return [(FLOOR, wide), (a, wide), (a + wide - lip, lip), (TOP + 1, lip)]


def groove(slot, c, grow=0.0):
    a, b, o = slot; p = profile(c, grow)
    sec = CrossSection([np.array([(D + w, z) for z, w in p] + [(D - w, z) for z, w in p[::-1]])])
    va = R.XY[a] - R.XY[o]; vb = R.XY[b] - R.XY[o]; a0 = math.degrees(math.atan2(va[1], va[0])); a1 = math.degrees(math.atan2(vb[1], vb[0]))
    if (a1 - a0) % 360 > 180: a0 = a1
    m = Manifold.revolve(sec, 240, 60.0).rotate((0, 0, a0)).translate((*R.XY[o], 0))
    for n in (a, b): m += pit(n, c, grow)
    return m


def pit(n, c, grow=0.0, hole=None):
    """Round end of a groove. `hole` opens the lip to that radius, for the way in and out."""
    p = profile(c, grow) if hole is None else [(FLOOR, hole), (TOP + 1, hole)]
    sec = CrossSection([np.array([(0, FLOOR)] + [(w, z) for z, w in p] + [(0, TOP + 1)])])
    return Manifold.revolve(sec, 96).translate((*R.XY[n], 0))


def plate(slots, holes, c=0.35, grow=0.0, outline=None):
    """Plate with grooves. holes = {node: foot radius}. grow makes every opening wider, like a thin print."""
    if outline is None:
        h = 156 / 2 / math.cos(math.pi / 6); outline = [(h * math.cos(math.radians(60 * k)), h * math.sin(math.radians(60 * k))) for k in range(6)]
    m = poly(outline, 0, TOP)
    for s in slots: m -= groove(s, c, grow)
    for n, r in holes.items(): m -= pit(n, c, grow, r + c + grow)
    return m


def bar(width=14.0, high=6.0):
    """Bar with the big foot at the origin and the small foot at (38, 0), in the height it has on the plate."""
    b = cyl(width / 2, TOP, TOP + high) + cyl(width / 2, TOP, TOP + high, D) + box(0, D, -width / 2, width / 2, TOP, TOP + high)
    for x, r in ((0, BIG), (D, SMALL)):
        k = FOOT + 0.8 + (BIG - r)                       # both feet share one cone line, so one lip holds both
        b += cyl(r, FOOT, k, x) + cyl(r, k, k + r - NECK, x, r1=NECK) + cyl(NECK, k + r - NECK - 0.01, TOP + 0.01, x)
    return b


def place(b, P, Q):
    return b.rotate((0, 0, math.degrees(math.atan2(Q[1] - P[1], Q[0] - P[0])))).translate((P[0], P[1], 0))


HOLES = {12: BIG, 7: SMALL, 4: BIG, 3: SMALL}


def opening(n, half, step=0.05, hole=0.0):
    """Radius of the largest disc that passes the lip near a node, from a fine picture of the lip opening."""
    from scipy.ndimage import distance_transform_edt
    g = np.arange(-14, 14.001, step); x, y = np.meshgrid(R.XY[n][0] + g, R.XY[n][1] + g, indexing='ij'); inside = np.zeros(x.shape, bool)
    for a, b, c, u0, du in R.ARCS:
        th = (np.arctan2(y - c[1], x - c[0]) - u0 + np.pi) % (2 * np.pi) - np.pi; f = np.clip(th / du, 0, 1); th = u0 + f * du
        inside |= np.hypot(x - c[0] - D * np.cos(th), y - c[1] - D * np.sin(th)) <= half
    inside |= np.hypot(x - R.XY[n][0], y - R.XY[n][1]) <= hole
    return distance_transform_edt(inside).max() * step


def lift(board, b, P, Q, pivot='big'):
    """Largest rise in mm of the free foot when the other foot stays in its groove, over tilt, twist and small shifts."""
    base = place(b, P, Q); e = (Q - P) / np.linalg.norm(Q - P); up = np.array([e[1], -e[0], 0.0]); best = 0.0
    at = (*P, 5.0) if pivot == 'big' else (*Q, 5.0); sgn = 1 if pivot == 'big' else -1
    rng = np.random.default_rng(1)
    board = board ^ (cyl(13, -1, 20, *P) + cyl(13, -1, 20, *Q) + box(-D / 2, D / 2, -11, 11, -1, 20).rotate((0, 0, math.degrees(math.atan2(e[1], e[0])))).translate((*((P + Q) / 2), 0)))
    for deg in np.arange(0.5, 15.1, 0.5):
        t = turn(base, up, sgn * deg, at); ok = False
        if board_hit(board, t) < 1e-3: ok = True
        else:
            for _ in range(160):
                s = rng.uniform(-1, 1, 3) * (0.9, 0.9, 0.8)
                u = turn(t, e.tolist() + [0], rng.uniform(-3, 3), at) if _ % 2 else t
                if board_hit(board, u.translate(tuple(s))) < 1e-3: ok = True; break
        if not ok: break
        best = deg
    return best, D * math.sin(math.radians(best))


def escape(board, b, P, Q, tries=4000, seed=1):
    """Random small moves that always keep the bar out of the plate and prefer going up. Returns the height won by the big foot."""
    e = (Q - P) / np.linalg.norm(Q - P); mid = (P + Q) / 2
    board = board ^ (cyl(14, -1, 20, *P) + cyl(14, -1, 20, *Q) + box(-D / 2, D / 2, -11, 11, -1, 20).rotate((0, 0, math.degrees(math.atan2(e[1], e[0])))).translate((*mid, 0)))
    rng = np.random.default_rng(seed); base = place(b, P, Q); best = np.zeros(6); top = -1.0
    def put(s):
        m = turn(turn(turn(base, (e[1], -e[0], 0), s[3], (*P, 5)), (e[0], e[1], 0), s[4], (*P, 5)), (0, 0, 1), s[5], (*P, 5)); return m.translate(tuple(s[:3]))
    cur = np.zeros(6)
    for k in range(tries):
        s = cur + rng.normal(0, 1, 6) * (0.15, 0.15, 0.15, 0.6, 0.6, 0.4) * rng.choice((0.3, 1, 2)); s[3] = min(25, max(-3, s[3]))
        if overlap(board, put(s)) > 2e-3: continue
        if s[2] > cur[2] - 0.05 * rng.exponential(): cur = s
        top = max(top, cur[2])
        if top > 7: break
    return round(float(top), 2)


def board_hit(board, m): return overlap(board, m)


if __name__ == '__main__':
    c = 0.35
    full = plate(R.SLOTS, HOLES, c); b = bar()
    print('plate pieces', len(full.decompose()), 'volume', round(full.volume() / 1000, 1), 'cm3')
    report('plate', full); report('bar, feet up', b.rotate((180, 0, 0)))
    mv = R.components(c); d, prev = R.bfs(mv, (7, 12)); r = [R.OUT]
    while r[-1] in prev: r.append(prev[r[-1]])
    r = r[::-1]
    for dc in (0.35, 0.2, 0.0):                         # 0.2 and 0 mean the print ate 0.15 or 0.35 mm per side
        brd = full if dc == c else plate(R.SLOTS, HOLES, dc); low = 9; hit = 0; n = 0
        for u, v in zip(r, r[1:]):
            a, bb, path = R.curve(mv[u][v], 8)
            for s, t in path:
                s, t = R.pull(a, bb, s, t); P, Q = R.arc(a, s)[0], R.arc(bb, t)[0]
                feet = place(b, P, Q) ^ box(-120, 120, -120, 120, 0, TOP - 0.05)
                g = gap(brd, feet); low = min(low, g); hit += g == 0; n += 1
        print(f'route sweep with {dc} mm per side: {n} poses, smallest gap {low:.2f} mm, touching {hit}')
    # can a foot rise through the lip at a crossing?
    for half in (2.85, 3.05):
        o = {n: opening(n, half) for n in sorted({x for s in R.SLOTS for x in s[:2]}) if n not in HOLES}
        k = max(o, key=o.get); print(f'lip half width {half}: widest round opening at a crossing, radius {o[k]:.2f} mm at node {k}; the small foot is {SMALL}', flush=True)
        for n in (7, 3): print(f'   small hole at node {n}: widest round opening {opening(n, half, hole=SMALL + half - NECK):.2f} mm; the big foot is {BIG}', flush=True)
    # the big foot over a small hole, the small foot over a big one: the two "wrong way round" standing places
    for (P, Q) in ((7, 12), (3, 4)):
        for g in (0.0, 0.2): print(f'wrong way round at big {P}, small {Q}, holes {g} mm wide of size: the bar can be worked up', escape(plate(R.SLOTS, HOLES, c, g), b, R.XY[P], R.XY[Q]), 'mm of 6.2', flush=True)
    # the small foot over a big hole
    for node in (4, 12):
        for (P, Q) in sorted(d):
            if Q == node:
                a, h = lift(full, b, R.XY[P], R.XY[Q]); print(f'small foot over the big hole {node}, big foot at {P}: tilts {a:.1f} degrees, rises {h:.1f} mm of the {TOP - FOOT:.1f} needed')
