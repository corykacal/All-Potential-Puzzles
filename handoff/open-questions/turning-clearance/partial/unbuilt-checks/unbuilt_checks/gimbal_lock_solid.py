"""Gimbal Lock: three nested rings printed flat in one go. What does a slicer see at the axles and flags?

Run: python gimbal_lock_solid.py
Sizes are those of gimbal_lock_keyhole.py. C is the middle ring, G the ring inside it, P the ring outside it.
The axle of G passes through the wall of C and ends in a flag, which swings through a slot in the inner wall of P.
"""
from common import *

H, GAP, HUB, FLAG, HALF, CHAN, POCKET, DEPTH = 17.0, 0.45, 2.5, 5.5, 1.6, 2.95, 5.95, 3.85
RG, RC, RP = 31.0, 41.0, 51.0


def along_y(m): return m.rotate((-90, 0, 0))                      # an upright solid laid along +y


def nest(flag, gap=GAP, drop=0.0, roof=False):
    """G, C, P in the flat printing pose. flag = direction in degrees, 0 sideways, 90 up. roof = 45 degree undersides."""
    z = H / 2
    tear = lambda r: along_y(cyl(r, 0, RC + 3.4)) if not roof else along_y(poly([(r * math.cos(t), r * math.sin(t)) for t in np.linspace(-math.pi * 5 / 4 + 0, math.pi / 4, 40)] + [(0, r * math.sqrt(2))], 0, RC + 3.4))
    G = cyl(RG, 0, H) - cyl(RG - 9.5, -1, H + 1)
    axle = tear(HUB) ^ box(-9, 9, RG - 4, RC + 3.4, -9, 9)
    f = box(0, FLAG, RC + GAP, RC + 3.4, -HALF, HALF).rotate((0, -flag, 0))
    G = G + (axle + f).translate((0, 0, z))
    C = cyl(RC, 0, H) - cyl(RG + gap, -1, H + 1) - (tear(HUB + gap) ^ box(-9, 9, RG - 1, RC + 1, -9, 9)).translate((0, 0, z))
    P = cyl(RP, 0, H) - cyl(RC + gap, -1, H + 1) - box(-CHAN, CHAN, RC, RC + DEPTH, -1, H + 1) - along_y(cyl(POCKET, RC - 1, RC + DEPTH)).translate((0, 0, z))
    return G, C, P


if __name__ == '__main__':
    for name, a in (('sideways', 0), ('up', 90), ('down', 270)):
        G, C, P = nest(a); print('flag', name, 'smallest gaps G-C %.2f, G-P %.2f, C-P %.2f' % (gap(G, C), gap(G, P), gap(C, P)))
        report('the nest as printed', G + C + P)
    for growth in (0.1, 0.2, 0.225): print(f'  outlines {growth} mm fat per side: gap between rings left {GAP - 2 * growth:.2f} mm')
    G, _, _ = nest(90); r = printable(G); print('  unsupported reach of the axle past its ring:', [f['size'] for f in r['faults'] if f['kind'] in ('overhang', 'island')], 'mm; the repository limit is 1.2')
