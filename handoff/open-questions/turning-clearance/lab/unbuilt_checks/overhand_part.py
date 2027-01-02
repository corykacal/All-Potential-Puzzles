"""Overhand: the joint that would be printed, its click, its sag, and a test part of three elbows.

Run: python overhand_part.py      (seconds; writes overhand_elbow_short.stl and overhand_elbow_long.stl)
Each joint face carries a ridge across the bar and, in the second version, a ring-shaped cone round the cord hole.
The ridge fits after half a turn. The cone keeps the two faces on one axis while they turn.
"""
import sys
from common import *
from overhand_solid import elbow, octagon, LEN, N

AF, BORE, RIDGE = 15.8, 4.0, 2.0


def key(grow=0.0, cone=True):
    """Ridge along x on a face at z = 0, pointing up. grow makes the groove."""
    r = poly([(-RIDGE - grow * 1.5, 0), (RIDGE + grow * 1.5, 0), (0.3, RIDGE + grow - 0.3 + 0.3 * 0), (-0.3, RIDGE + grow - 0.3)], -AF, AF).transform([[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]])
    return r + cyl(5.0 + 1.5 * grow, 0, RIDGE + grow, r1=3.0 + 0.5 * grow) if cone else r


def body(la, lb, cone=True, gapface=0.1):
    """Elbow lying flat: groove end at -x, ridge end at +y. Arms la and lb from the corner."""
    a, b = np.array([1.0, 0, 0]), np.array([0, 1.0, 0]); m = elbow(a, la - gapface / 2, b, lb - gapface / 2, AF)
    m -= cyl(BORE / 2, -la - 5, 0.5).rotate((0, 90, 0)) + cyl(BORE / 2, 0, lb + 5).rotate((-90, 0, 0)) + Manifold.sphere(BORE / 2 + 0.6, 48)
    top = key(cone=cone) ^ CrossSection([octagon(AF - 0.8)]).extrude(5); top -= cyl(BORE / 2, -1, 5)
    m += top.translate((0, 0, -0.01)).rotate((-90, 0, 0)).translate((0, lb - gapface / 2, 0))
    m -= key(0.2, cone).rotate((0, 90, 0)).translate((-la + gapface / 2 - 0.001, 0, 0))
    return m


def lift_needed(cone, deg, shift=0.0):
    """How far two faces must stand apart at a given turn, with the axis shifted sideways by `shift`."""
    oct_ = CrossSection([octagon(AF)]); lower = oct_.extrude(6).translate((0, 0, -6)) + (key(cone=cone) ^ CrossSection([octagon(AF - 0.8)]).extrude(5))
    upper = (oct_.extrude(8) - key(0.2, cone)).rotate((0, 0, deg)).translate((shift, 0, 0)); lo, hi = 0.0, 3.0
    for _ in range(12):
        m = (lo + hi) / 2; lo, hi = (m, hi) if overlap(lower, upper.translate((0, 0, m))) > 1e-3 else (lo, m)
    return hi


if __name__ == '__main__':
    for cone in (False, True):
        print('with a cone round the hole' if cone else 'ridge alone', '- lift needed by angle:', {a: round(lift_needed(cone, a), 2) for a in (0, 5, 10, 20, 30, 45, 90, 135, 170, 180)})
        s = [x for x in np.arange(0, 2.01, 0.05) if lift_needed(cone, 0, x) < 0.02]; print('   sideways play along the ridge when shut: %.2f mm, or the slack of the cord in its hole if that is less' % max(s))
    vol = 0.0
    for i in range(N): vol += body(LEN[i] / 2, LEN[(i + 1) % N] / 2).volume()
    for fill in (0.35, 0.6, 1.0):
        w = vol * 1.24e-6 * fill * 9.81; L = 271.0; m = w * L / 2
        print(f'chain printed at {fill:.0%} of solid: {vol * 1.24e-3 * fill:.0f} g; held level by one end the first joint carries {m:.0f} N mm, so the cord must pull {m / (AF / 2):.1f} N to keep it shut')
    for T in (5, 10, 15): print(f'cord at {T} N: turning torque about {T * math.tan(math.radians(45) + math.atan(0.3)) * 6.0:.0f} N mm with the ridge flanks at 45 degrees, friction 0.3, 6 mm from the axis')
    short = body(9.0, 9.0); long = body(18.0, 31.5); report('short elbow (two 18 mm arms)', short.translate((0, 0, AF / 2))); report('long elbow', long.translate((0, 0, AF / 2)))
    if short.decompose().__len__() == 1: print(stl(short.translate((0, 0, AF / 2)), 'overhand_elbow_short.stl'), stl(long.translate((0, 0, AF / 2)), 'overhand_elbow_long.stl'))
    for c in (False, True): x = body(9, 9, c); print('   thinnest place of a short arm between its two joint grooves and the mitre: volume', round(x.volume()), 'mm3')
