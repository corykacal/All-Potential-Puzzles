"""Locksmith test part: one lane of the lock, one peg, and a short key in two halves. Builds, checks and writes the STL files.

Run: python locksmith_coupon.py [folder]      (needs numpy and manifold3d, about 30 s; the print check needs node)
The lane is the word .rl: from above the peg is pushed left, then right. From below a peg on the left is refused.
"""
import os, sys
import numpy as np
import locksmith_lane as lane
from parts import box, prism, move, turn, shared, gap, stl, printable

P = lane.PICK; WORD = '.rl'
THICK, PEG, SLOT = lane.sizes(P); LONG = len(WORD) * P['pitch']
RAIL_W, PEG_W, WALL = 4.0, 4.4, 1.6; GROOVE_W = PEG_W + 2 * P['clear']; WIDE = GROOVE_W + 2 * WALL
SHELL = 4.0; BACK = 3.0; GRIP = 16.0
HOLE_GAP = .25          # around the peg in the key's covers
PEG_AT = 8.0            # height of the peg above the lower end of the key


def block():
    """Open channel, mouth up. x from the left slot wall, y = 0 is the slot's back wall."""
    m = box(-SHELL, SLOT + SHELL, -BACK, WIDE + .6, 0, LONG) - box(0, SLOT, 0, WIDE + 1, -1, LONG + 1)
    z, L, R = lane.rails(WORD, P); y0 = P['clear'] + WIDE / 2 - RAIL_W / 2; keep = (z >= 0) & (z <= LONG); z, L, R = z[keep], L[keep], R[keep]
    for h, side in ((L, 0), (R, 1)):
        on = np.flatnonzero(h > 1e-9)
        for run in np.split(on, np.flatnonzero(np.diff(on) > 1) + 1):
            i = [run[0]] + [k for k in run[1:-1] if abs(h[k + 1] - 2 * h[k] + h[k - 1]) > 1e-9] + [run[-1]]
            pts = [(-.5, z[i[0]])] + [(h[k], z[k]) for k in i] + [(-.5, z[i[-1]])]
            pts = [(x if not side else SLOT - x, LONG - q) for x, q in pts]; m += prism(pts, y0, y0 + RAIL_W, 'y')
    return m


def half(left=True, c=0.0):
    """One half of the key, in key coordinates: x 0..THICK, y 0..WIDE, z up from the lower end."""
    top = LONG + PEG_AT + GRIP; x1 = THICK / 2; m = box(0, x1, 0, WIDE, 0, top); mid = WIDE / 2; s = P['stroke'] / 2
    m -= box(-1, P['groove'], mid - GROOVE_W / 2, mid + GROOVE_W / 2, -1, LONG + PEG_AT + 6)                # the lane groove
    z0, z1 = PEG_AT - P['tall'] / 2, PEG_AT + P['tall'] / 2; g = HOLE_GAP
    m -= box(-1, x1 + 1, mid - PEG_W / 2 - g, mid + PEG_W / 2 + g, z0 - g, z1 + g)                          # hole for the peg
    m -= box(x1 - s - P['collar'] / 2 - .1, x1 + 1, mid - PEG_W / 2 - g, mid + PEG_W / 2 + g, z0 - 1.2 - g, z1 + 1.2 + g)   # room for the collar
    for z in (LONG / 2 + 8, top - 7): m -= box(x1 - 4.2, x1 + 1, mid - 2.15, mid + 2.15, z - 2.15, z + 2.15)  # dowel holes
    return m if left else m.mirror((1, 0, 0)).translate((THICK, 0, 0))


def peg():
    """Centred at the origin, long way along x."""
    t, c, L = P['tall'] / 2, P['chamfer'], PEG / 2
    body = prism([(-L, -t + c), (-L + c, -t), (L - c, -t), (L, -t + c), (L, t - c), (L - c, t), (-L + c, t), (-L, t - c)], -PEG_W / 2, PEG_W / 2, 'y')
    return body + box(-P['collar'] / 2, P['collar'] / 2, -PEG_W / 2, PEG_W / 2, -t - 1.2, t + 1.2)


def dowel(): return box(0, 4, 0, 4, 0, 8)


def place(depth, u, c=0.0, y=0.0):
    """Key and peg with the peg `depth` below the upper mouth, offset u, the key shifted by c."""
    x = (SLOT - THICK) / 2 + c; z = LONG - depth - PEG_AT; key = half(True) + half(False)
    return move(key, x, P['clear'] + y, z), move(peg(), x + THICK / 2 + u, P['clear'] + y + WIDE / 2, LONG - depth)


def sweep(wall, step=.5):
    """Follow the peg down and back up with exact solids. Returns smallest gaps and the worst shared volume."""
    z, lo, hi, _ = lane.bounds(WORD, P); s = P['stroke'] / 2; worst = [9.0, 9.0, 0.0]; u = -s; track = []
    for path in (np.arange(-9, LONG + 9, step), np.arange(LONG + 9, -9, -step)):
        for d in path:
            k = int(round((d - z[0]) / lane.DZ)); u = min(max(u, max(lo[k], -s) + .02), min(hi[k], s) - .02); key, p = place(d, u)
            worst[0] = min(worst[0], gap(key, wall)); worst[1] = min(worst[1], gap(key, p)); worst[2] = max(worst[2], shared(p, wall)); track.append((round(float(d), 1), round(float(u), 2)))
    return worst, track


def main(out=None):
    wall = block(); s = P['stroke'] / 2
    print('block %.1f x %.1f x %.1f mm, key %.1f x %.1f x %.1f mm, peg %.1f x %.1f x %.1f mm' % (SLOT + 2 * SHELL, WIDE + .6 + BACK, LONG, THICK, WIDE, LONG + PEG_AT + GRIP, PEG, PEG_W, P['tall'] + 2.4))
    (a, b, v), track = sweep(wall)
    print('down and up: smallest gap key to block %.2f mm, key to peg %.2f mm, peg inside block %.3f mm3' % (a, b, v))
    print('peg offset at the two turns:', track[0], track[len(track) // 2], track[-1])
    (sure, _), _, _ = lane.drive('.l.', P, (-s, -s), (-8, 3 * P['pitch'] + 8)); least = 9
    for c in np.linspace(-P['clear'], P['clear'], 5):
        for y in (-P['clear'], 0, P['clear']):
            b = (place(LONG + P['tall'] / 2 - 1.5, -sure, c, y)[1] ^ wall).bounding_box(); least = min(least, b[3] - b[0])
    print('from below with the peg left, pushed in 1.5 mm: the rail end catches at least %.2f mm of the peg, for every shift of the key' % least)
    key, p = place(LONG + P['tall'] / 2 - 1.5, sure + P['lead'] + .1, 0); print('from below with the peg right, after the lead-in has nudged it: shared volume %.3f mm3' % (shared(p, wall) + shared(key, wall)))
    loose = half(True) + half(False); far = [shared(move(peg(), THICK / 2 + sgn * (s + 1.0), WIDE / 2, PEG_AT), loose) for sgn in (-1, 1)]
    print('peg pushed 1 mm past its stop meets %.1f and %.1f mm3 of the key' % tuple(far))
    tilt = min(shared(move(turn(turn(peg(), (0, 1, 0), a), (0, 0, 1), b), THICK / 2 + s + out, WIDE / 2 + dy, PEG_AT + dz), loose)
               for out in (1.5, 2.5) for a in (-12, -6, 0, 6, 12) for b in (-12, 0, 12) for dy in (-.5, 0, .5) for dz in (-.8, 0, .8))
    print('the same with the peg tipped up to 12 degrees and shifted, 270 poses: at least %.1f mm3, so it stays in' % tilt)
    parts = {'locksmith_block': wall, 'locksmith_key_left': turn(half(True), (0, 1, 0), 90), 'locksmith_key_right': turn(half(False), (0, 1, 0), -90),
             'locksmith_peg': turn(peg(), (1, 0, 0), 90), 'locksmith_dowel': dowel()}
    faults = 0
    for name, m in parts.items():
        b = m.bounding_box(); m = m.translate((-b[0], -b[1], -b[2])); r = printable(name, m); faults += len(r['faults']) if r else 0
        if out: os.makedirs(out, exist_ok=True); stl(m, os.path.join(out, name + '.stl'))
    return dict(gap_key=a, gap_peg=b, inside=v, stop=least, keep=min(far + [tilt]), faults=faults)


if __name__ == '__main__': main(sys.argv[1] if len(sys.argv) > 1 else None)
