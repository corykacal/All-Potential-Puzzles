# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""One key that turns a quarter at a dock, checked with every lean its guides allow.

research/universal/quarter_key.md describes the parts and proves what the checks mean.

exact   whole micrometres and rational turns. Every stop, for all leans at once.
swarm   loose keys and sliders in all six directions of motion that try to cheat (needs numpy).

Run `python -B lab/quarter_key.py` for the tables of the note.

x runs along the tray, y along the shaft, depth down from the level axis of the shaft. A cam has
a long blade and a wide blade at right angles. At turn 0 the long blade points along x and the
wide one down. At a quarter turn the long blade points down and the wide one back. A mark (p, q)
of a cam lies p along the long blade and q along the wide one, in the middle plane of the cam.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as F
from math import asin, atan, degrees, isqrt


@dataclass(frozen=True)
class Size:
    """All lengths in micrometres. `gap` is the free space on each side in every guide."""
    gap: int = 300
    wall: int = 4000          # depth of the tops of the walls between lanes
    floor: int = 8400         # depth of the lane floors and of the closed card
    pit: int = 12200          # depth of the pockets and crossings
    wide: int = 7400          # reach of the wide blade, which holds the slider in travel
    wide_half: int = 2800     # half its width
    long: int = 10800         # reach of the long blade, which looks for the pockets
    long_half: int = 1200     # half its width
    thick: int = 3000         # thickness of a cam along y
    cross: int = 3600         # width along x of the crossing between two lanes
    lane: int = 4000          # width of a lane along y
    rib: int = 2400           # thickness of a wall between two lanes
    dock: int = 11000         # distance between two docks
    before: int = 2000        # a pocket starts this far before its dock
    after: int = 7500         # and ends this far behind it
    wing: int = 6000          # reach of each half wing
    wing_half: int = 1600     # half its thickness
    pair: int = 3500          # distance along y between the two half wings at one end
    disc: int = 11000         # radius of the round disc that runs in a groove along x
    disc_thick: int = 3000
    shaft: int = 3000         # radius of the shaft and of its two bearings
    span: int = 86000         # distance between the two bearings
    ends: int = 100000        # distance between the outermost half wings
    guide: int = 37000        # guided length of a slider along y, less a tenth of its rib
    length: int = 130000      # length of a slider along x
    tall: int = 13000         # height of a slider


def up(x):
    return -((-x.numerator) // x.denominator)


def lean(S):
    """Largest sine of the turn of the shaft in the level plane.

    The disc of radius R and thickness T bears on the sides of its groove below the slot for the
    shaft, at height q and at x on both sides, x^2 + q^2 = R^2. So 2 x sin + T cos <= T + 2 gap,
    and the sine is at most gap / (x - T/10) while that is at most 1/5."""
    q = S.shaft + 2 * S.gap
    s = F(S.gap) / (isqrt(S.disc ** 2 - q ** 2) - F(S.disc_thick, 10))
    assert s <= F(1, 5)
    return s


def dip(S):
    """Largest slope of the shaft up or down."""
    return F(2 * S.gap, S.span)


def tilt(S):
    """Largest slope of a slider about the directions x and depth."""
    return F(2 * S.gap, S.guide)


def roll(S):
    """Largest slope of a slider about y."""
    return F(2 * S.gap, S.length)


def second(S, reach):
    """A mark at this reach is at most this far, along x and in depth, from its level place."""
    return F(9, 10) * reach * (lean(S) ** 2 + dip(S) ** 2)


def lift(S):
    """Largest error in depth between a mark of a cam and a slider. The card has less."""
    return up(2 * S.gap + second(S, S.long) + S.tall * (tilt(S) ** 2 + roll(S) ** 2))


def skew(S, reach=11000):
    """Largest error of the distance along x between two marks at most `reach` apart."""
    turned = tilt(S) * (lean(S) + dip(S)) + tilt(S) ** 2 + roll(S) ** 2 + roll(S)
    return up(2 * second(S, S.long) + reach * turned)


def slip(S):
    """Largest error along x of a pocket of a slider."""
    return up(S.gap + S.tall * roll(S) + S.length * (tilt(S) ** 2 + roll(S) ** 2))


def blades(S):
    """Half width, distance of the tip corners, and marks of the round tip for both blades. Every
    mark is rounded into the plastic."""
    out = []
    for reach, half in ((S.wide, S.wide_half), (S.long, S.long_half)):
        out.append((half, isqrt(reach ** 2 - half ** 2),
                    [(isqrt(reach ** 2 - v * v), v) for v in range(-half, half + 1, half // 8)]))
    (h, e, tip), long = out
    return ("wide", h, e, [(v, u) for u, v in tip]), ("long", *long)


GRID = 1000
LOW, HIGH = -120, 1140      # from 13.7 degrees backward to 97.5 degrees


def turn(i):
    """Sine and cosine of the turn 2 arctan(i/GRID), as whole numbers over the third one."""
    return 2 * GRID * i, GRID * GRID - i * i, GRID * GRID + i * i


def angle(i):
    return 2 * degrees(atan(i / GRID))


def deep_marks(blade, ends, top):
    """Marks of a blade that are deeper than `top` at both ends: those of its tip, and on each
    side of the blade the one nearest to the axis."""
    name, half, edge, tip = blade
    out = [m for m in tip if all(m[0] * s + m[1] * c > top * n for s, c, n in ends)]
    for v in (-half, half):
        along = [(s, c, n) if name == "long" else (c, s, n) for s, c, n in ends]
        if all(a > 0 for a, b, n in along):
            u = max((top * n - v * b) // a + 1 for a, b, n in along)
            if 0 <= u <= edge:
                out.append((u, v) if name == "long" else (v, u))
    return out


def held(S, i, top, M):
    """True when two marks of one blade are deeper than `top` and too far apart for one crossing,
    for every turn between steps i and i+1. Then no wall passes the cam, wherever the key is.

    Depth, and distance along x, are sine curves of the turn. A positive piece of such a curve
    that is shorter than half a period is smallest at an end."""
    ends = (turn(i), turn(i + 1))
    low = S.cross + skew(S)
    high = S.dock - low - 20          # a cell turns less than 0.0021, so 20 covers its middle
    s, c, n = ends[0]
    for blade in M:
        deep = deep_marks(blade, ends, top)
        if not deep:
            continue
        p, q = min(deep, key=lambda m: m[0] * c - m[1] * s)
        for m in deep:
            d = [((m[0] - p) * b - (m[1] - q) * a, k) for a, b, k in ends]
            if all(low * k < x < high * k for x, k in d):
                return True
    return False


def probes(S, i, loss):
    """True when the tip of the long blade is deeper than every closed floor, for these turns."""
    return all(S.long * s > (S.floor + loss) * n for s, c, n in (turn(i), turn(i + 1)))


def reach_left(S, i):
    """The end of the shaft is at most this far before or behind its dock at step i."""
    s, c, n = turn(i)
    f, g, e = S.wing_half, S.gap, up(second(S, S.wing + S.wing_half))
    if c >= 0:
        return up(F((f + g) * (s + c) - f * n + g * c, s)) + 2 * e
    return g + e


def reach_right(S, i):
    """Upper bound from the round end of the recess alone, for the turns of this cell."""
    g, e = S.gap, up(second(S, S.wing + S.wing_half))
    rim = isqrt(S.wing ** 2 + S.wing_half ** 2) + 1 + g
    best = S.dock
    for f in (S.wing_half, -S.wing_half):           # the two corners of the lower tip
        deep = min(F(S.wing * s + f * c, n) for s, c, n in (turn(i), turn(i + 1))) - g - e
        out = min(F(S.wing * c - f * s, n) for s, c, n in (turn(i), turn(i + 1)))
        best = min(best, isqrt(rim ** 2 - int(deep) ** 2) + 1 - int(out) + e + 1)
    return best


def sideways(S, i):
    """Smallest spare length along x with which the key stands at one dock for these turns:
    both half wings of an end in the same dock, both ends in the same dock, and the tip of
    every long blade clear of the pockets of the docks on both sides."""
    near, far = reach_left(S, i), reach_right(S, i)
    yaw = lean(S)
    s, c, n = turn(i)
    s2, c2, n2 = turn(i + 1)
    right = F(S.long * c, n)
    left = min(0, F(S.long * c2, n2))
    e = second(S, S.long)
    return min(S.dock - 2 * far - S.pair * yaw,
               S.dock - 2 * near - S.ends * yaw,
               S.dock - S.after - slip(S) - near + left - e,
               S.dock - S.before - slip(S) - near - right - e)


def barriers(S):
    """Spare lengths with which the two outermost turns are impossible."""
    f, g, e = S.wing_half, S.gap, second(S, S.wing + S.wing_half)
    s, c, n = turn(-LOW)
    back = F(2 * (S.wing * s + f * c), n) - 2 * f - 2 * g - S.pair * dip(S) - 2 * e
    s, c, n = turn(HIGH)
    over = F(2 * (S.wing * -c + f * s), n) - 2 * f - 2 * g - S.pair * lean(S) - 2 * e
    return min(back, over)


def same_wall(S):
    """True when all marks of a cam are inside the thickness of a wall while the shaft is within
    a tenth of a millimetre of its middle."""
    a, b = dip(S) + tilt(S), lean(S) + tilt(S)
    return F(51, 50) * S.long ** 2 * (a * a + b * b) < (F(S.rib, 2) - 100) ** 2


def proof(S, extra=0):
    """None when some stop can fail. Otherwise the first step at which a crossing can be used and
    the smallest spare length along x. `extra` is a further loss of height at every stop."""
    if not same_wall(S) or barriers(S) <= 0:
        return None
    M = blades(S)
    loss = lift(S) + extra
    first = None
    spare = S.dock
    for i in range(LOW, HIGH):
        if held(S, i, S.wall + loss, M):
            continue
        if not probes(S, i, loss):
            return None
        first = i if first is None else first
        spare = min(spare, sideways(S, i))
        if spare <= 0:
            return None
    return first, spare


def margin(S):
    """Largest further loss of height, to 5 micrometres, with which every stop still holds."""
    if proof(S) is None:
        return None
    M = blades(S)
    base = lift(S)
    best = S.long
    for i in range(LOW, HIGH):
        tip = min(S.long * s // n for s, c, n in (turn(i), turn(i + 1))) - S.floor - base - 1
        if tip >= best or held(S, i, S.wall + base + best, M):
            continue
        lo, hi = max(tip, 0), best          # holds at lo, not by the blades at hi
        while hi - lo > 5:
            mid = (lo + hi) // 2
            if held(S, i, S.wall + base + mid, M):
                lo = mid
            else:
                hi = mid
        best = lo
    assert proof(S, best) is not None
    return best


def plays(S):
    """Spare lengths of a legal push with the key level and at its dock: the sweep of the long
    blade in its pocket, its bottom, the crossing, the lane, and the wide blade over the walls."""
    sweep = isqrt(S.long ** 2 - S.floor ** 2) + 1
    return {"pocket behind": S.after - sweep, "pocket before": S.before - S.long_half,
            "pocket bottom": S.pit - S.long, "crossing": S.cross // 2 - S.long_half,
            "lane": (S.lane - S.thick) // 2, "wall": S.wall - S.wide_half,
            "wide blade over the floor": S.floor - S.wide}


def turns(S):
    """Degrees: the wide blade holds up to the first, the long blade from the second to the third."""
    wide, long = blades(S)
    top = S.wall + lift(S)
    a = [i for i in range(0, HIGH) if held(S, i, top, (wide,))]
    b = [i for i in range(0, HIGH) if held(S, i, top, (long,))]
    assert b == list(range(b[0], b[-1] + 1)) and a == list(range(a[-1] + 1))
    return angle(a[-1] + 1), angle(b[0]), angle(b[-1] + 1)


def twist(S):
    """Degrees between two long blades before one can be in a crossing and the other on a floor."""
    return turns(S)[2] - degrees(asin((S.floor + lift(S)) / S.long))


def largest_gap(S=Size()):
    """Largest gap, in steps of 0.01 mm, for which every stop holds. More gap never helps."""
    lo, hi = S.gap // 10, 100
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if proof(replace(S, gap=10 * mid)) is None:
            hi = mid
        else:
            lo = mid
    return 10 * lo


def main():
    print("gap  lean   lost  spare  wide holds to  long holds   spare x  twist")
    for g in (200, 300, 400, 500):
        S = replace(Size(), gap=g)
        a, b, c = turns(S)
        print(f"{g/1000:.1f}  {float(lean(S)):.3f}  {lift(S)/1000:.2f}  {margin(S)/1000:.2f}   {a:.1f}"
              f"           {b:.1f} to {c:.1f}  {float(proof(S)[1])/1000:.2f}     {twist(S):.1f}")
    print("largest gap:", largest_gap() / 1000)
    print("level push, spare:", {k: v / 1000 for k, v in plays(Size()).items()})


if __name__ == "__main__":
    main()
