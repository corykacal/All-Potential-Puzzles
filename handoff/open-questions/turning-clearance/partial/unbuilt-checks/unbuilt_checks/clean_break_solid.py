"""Clean Break as solids: does a half turn clear when the ring of slices sits a little off, and what prints?

Run: python clean_break_solid.py      (about two minutes)
Frame: z is the axis of the ring, the cut is the plane y = 0, a flip turns the half y > 0 about the y axis.
"""
import sys
from common import *

RIM, MID, EDGE = 44.0, 16.0, 5.0       # outer radius, half height in the middle, half height at the rim
FLANGE, GROOVE = 17.0, 11.0             # flange radius, inner end of a tongue
T0, T1 = 3.0, 5.5                       # half height of a tongue at its neck and at its inner end
AX = 4.0                                # axle radius


def lens(cut=0.0, flange=FLANGE):
    """Outline (radius, height) of the ring of slices, shrunk by `cut`. 45 degree shoulders, so halves print flat."""
    a = flange + 0.5 + cut; h, e, r = MID - cut, EDGE - 0.41 * cut, RIM - cut
    return [(a, 0), (r, 0), (r, e), (r - (h - e), h), (a, h)]


def spin(points, deg=360.0):
    """Solid of revolution about z of an upper outline (radius, height) and its mirror image below."""
    up = CrossSection([np.array(points)]); dn = CrossSection([np.array([(r, -z) for r, z in points[::-1]])])
    return Manifold.revolve(up + dn, 180, deg)


def tongue(c=0.0):
    """Dovetail tongue, wider at its inner end, grown by c."""
    return [(GROOVE - c, 0), (FLANGE + 1, 0), (FLANGE + 1, T0 + c), (GROOVE + T1 - T0, T0 + c), (GROOVE - c, T1 + 2 * c)]


def half_ring(side, off, cut=0.25, chamfer=0.0, steps=5):
    """All slices of one half as one body, its ring turned `off` degrees. side +1 is y > 0. cut = gap per face."""
    body = Manifold()
    for k in range(steps + 1):
        inset = chamfer * (1 - k / steps) if chamfer else 0.0; y0 = cut + (chamfer * k / steps if chamfer else 0.0)
        y1 = cut + chamfer * (k + 1) / steps if chamfer and k < steps else 60
        t = [(r + (inset if r < FLANGE else 0), max(0, z - inset)) for r, z in tongue()]
        body += (spin(lens(inset)) + spin(t)) ^ box(-60, 60, y0, y1, -40, 40)
        if not chamfer: break
    return (body if side > 0 else body.rotate((0, 0, 180))).rotate((0, 0, off))


def hub(side, c=0.3, cham=0.0):
    """Half hub: a core with a dovetail groove round it, and a round flange on the cut. cham widens the slot mouth."""
    keep = box(-60, 60, 0.05, 60, -40, 40)
    core = (cyl(FLANGE, -MID, MID) ^ keep) + cyl(FLANGE, 0.05, 3).rotate((-90, 0, 0))
    core -= spin([(GROOVE - c, 0), (FLANGE + 9, 0), (FLANGE + 9, T0 + c), (GROOVE + T1 - T0, T0 + c), (GROOVE - c, T1 + 2 * c)])
    core -= cyl(AX + 0.2, -20, 20).rotate((-90, 0, 0))
    for k in range(5):
        if cham: core -= (spin([(GROOVE - c, 0), (FLANGE + 9, 0), (FLANGE + 9, T0 + c + cham * (1 - k / 5)), (GROOVE + T1 - T0, T0 + c + cham * (1 - k / 5)), (GROOVE - c, T1 + 2 * c + cham * (1 - k / 5))]) ^ box(-60, 60, 0, 0.05 + cham * (k + 1) / 5, -40, 40))
    return core if side > 0 else core.rotate((0, 0, 180))


def flip_check(off_a, off_b, chamfer, cut=0.25, step=3):
    """Sweep a half turn. Returns first angle that touches, and the deepest bite in mm over the turn."""
    A = half_ring(1, off_a, cut, chamfer); B = half_ring(-1, off_b, cut, chamfer); first = None; worst = 0.0
    for a in range(0, 181, step):
        M = A.rotate((0, a, 0)); v = overlap(M, B)
        if v > 1e-4:
            if first is None: first = a
            # bite measured along the axle: pull the halves apart until they clear
            lo, hi = 0.0, 4.0
            for _ in range(9):
                m = (lo + hi) / 2
                if overlap(M.translate((0, m, 0)), B) > 1e-4: lo = m
                else: hi = m
            worst = max(worst, hi)
    return first, worst


def allowed(angle, chamfer=0.0, cut=0.25):
    """Largest common ring error, in degrees, that is free of contact at this angle of the flip."""
    lo, hi = 0.0, 4.0
    for _ in range(10):
        m = (lo + hi) / 2
        if overlap(half_ring(1, m, cut, chamfer).rotate((0, angle, 0)), half_ring(-1, m, cut, chamfer)) > 1e-4: hi = m
        else: lo = m
    return lo


def tongue_check(off, tcham, scham, step=3):
    """Tongues of the turning half against the hub of the other: first angle that touches with the ring off by `off`."""
    A = half_ring(1, off, 0.25, tcham) ^ cyl(FLANGE + 0.4, -20, 20); B = hub(-1, 0.3, scham)
    for a in range(0, 181, step):
        v = overlap(A.rotate((0, a, 0)), B)
        if v > 1e-4: return a, round(v, 3)
    return None, 0.0


def slice_half(a0, a1, rim=RIM, cham=0.8, side=1):
    """Upper half of one slice, printed on its middle plane. Two 3.1 mm holes take pins of filament."""
    z = half_ring(1, 0, 0.25, cham)                          # a full half ring with chamfered cut faces
    one = z.rotate((0, 0, a0)) ^ z.rotate((0, 0, a1 - 180)) if a1 - a0 < 180 else z.rotate((0, 0, a0))
    one = one ^ box(-60, 60, -60, 60, 0, 40)
    m = math.radians((a0 + a1) / 2)
    for r in (22.0, 34.0): one -= cyl(0.95, -1, 4, r * math.cos(m), r * math.sin(m))
    return one


if __name__ == '__main__':
    print('limit by arithmetic, both halves off the same way:', round(math.degrees(0.5 / (2 * RIM)), 2), 'degrees; only one half off:', round(math.degrees(0.5 / RIM), 2))
    for ch in (0.0, 0.8):
        for off in (0.25, 0.35, 0.5, 1.0, 2.0):
            f, w = flip_check(off, off, ch); print(f'chamfer {ch}: ring off {off} deg: first touch at {f} deg of the flip, halves would be forced {w:.2f} mm apart', flush=True)
    ang = list(range(90, 181, 10)); al = [allowed(a) for a in ang]
    print('ring error still free of contact, by angle of the flip:', {a: round(x, 2) for a, x in zip(ang, al)})
    for ch in (0.0, 0.8):
        for off in (1.0, 2.0):
            A = half_ring(1, off, 0.25, ch); B = half_ring(-1, off, 0.25, ch); row = {}
            for a in range(90, 121, 2):
                M = A.rotate((0, a, 0)); lo, hi = 0.0, 4.0
                if overlap(M, B) < 1e-4: row[a] = 0.0; continue
                for _ in range(8): m = (lo + hi) / 2; lo, hi = (m, hi) if overlap(M.translate((0, m, 0)), B) > 1e-4 else (lo, m)
                row[a] = round(hi, 2)
            v = list(row.values()); print(f'chamfer {ch}, ring off {off}: bite in mm from 90 degrees in steps of 2:', v, 'largest step', round(max(y - x for x, y in zip(v, v[1:])), 2), flush=True)
    for off in (0.0, 0.5, 1.0, 2.0):
        print(f'tongues against the other flange, ring off {off}:', {(t, c): tongue_check(off, t, c) for t, c in ((0.0, 0.0), (0.5, 0.5), (0.8, 0.8))}, flush=True)
    # the ring itself must slide through the two flanges, also a little off line
    H = hub(1, 0.3, 0.5) + hub(-1, 0.3, 0.5); ringz = spin(tongue()); print('ring in the hub: gap %.2f mm; hub halves with the second half tipped 0.5 and 1 degree:' % gap(ringz, H), [round(gap(ringz, hub(-1, 0.3, 0.5).rotate((0, a, 0))), 2) for a in (0.5, 1.0)])
    report('half hub, cut face down', hub(1, 0.3, 0.5).rotate((90, 0, 0)))
    for w in (30, 60, 90, 120):
        whole = (half_ring(1, 0, 0.25, 0.8) ^ half_ring(1, 0, 0.25, 0.8).rotate((0, 0, w - 180))); report(f'{w} degree slice in one piece, standing on a cut face', whole.rotate((90, 0, 0)))
    for w in (30, 120): report(f'{w} degree slice, upper half on the middle plane', slice_half(0, w))
