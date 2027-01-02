"""How far can a loose bar tilt in space, and how much of the cheat margin do tilt and bending take?

Upper bars slide along x and carry the mazes. Lower bars slide along y and carry the pins. Every
bar is a stiff body that may shift and turn in all six ways inside its play.
research/universal/crossbar_tilt.md has the theorem and the proof.

    q = flush(2, 2, 5)                  or drawers(2, 3, 4), sizes in millimetres
    space(q, error=.1)                  bounds on every tilt and on the drift of a pin
    margin(q, error=.1)                 further drift of every pin that is still harmless
    bending(q, push=100, material="PLA")  how far pin and wall give, by beam formulas

Without arguments it prints the tables of the note.
"""
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "flush-drawers", "theory"))
from tolerance import BETTER, blocked, drawers, flush, guides, last, margins  # noqa: E402

# What tolerance.py does not hold, read off flush-parts.js and drawers-parts.js.
#   rise   how far the lid can rise when the sides of its sloped hooks are exact, beyond the side gap there
#   bevel  height over which an edge of an upper bar is cut back, shoulder: the same at the top of a lower bar
#   crest  the same at the upper edge of the walls that guide the lower bars, foot: at the lower edge of the lid's rails
#   slope  height over which the wall beside a round home place is cut back
SHAPE = {"flush": dict(rise=.2, bevel=.4, shoulder=.4, crest=.6, foot=.6, slope=1.4, low=7),
         "drawers": dict(rise=0.0, bevel=.4, shoulder=0.0, crest=0.0, foot=0.0, slope=.4, low=7)}


def root(*parts):
    """Lower bound of the third direction cosine when the others are at most these."""
    return math.sqrt(1 - sum(x * x for x in parts))


def tilts(length, width, thick, room):
    """A box between two parallel planes that leave this much room. Largest sine of its nod and of its roll.

    Theorem 1 of the note: length |u| + width |v| + thick |w| <= thick + room for the unit row (u, v, w).
    """
    if thick >= min(length, width):
        raise ValueError("the box has to be flat")
    first = [room / (side - thick) for side in (length, width)]
    return [room / (side - thick * s) for side, s in zip((length, width), first)]


def rooms(q, error, layer):
    """Vertical room of the whole stack, and of an upper bar alone. Eight and six surfaces can be off in height."""
    s = SHAPE["flush" if "Hx" in q else "drawers"]
    rise = s["rise"] + (q["grip"] if "Hx" in q else q["clear"]) + 2 * error  # the lid climbs its slopes of 45 degrees
    return 2 * q["lift"] + rise + 8 * layer, q["lift"] + rise + 6 * layer, rise + 4 * layer


def held(q):
    """Drawers: shortest stretch over which an upper drawer lies on the cabinet with its full width, for all slides."""
    run, half = (q["m"] - 1) * q["pitch"], (q["S"] - q["D"]) / 2 - q["clear"]
    ledge = (q["ny"] - 1) / 2 * q["S"] + q["D"] / 2 + q["clear"]
    rests = [(-q["X"], -ledge), (ledge, q["X"])]
    rests += [(g - half, g + half) for g in ((j + 1 - q["ny"] / 2) * q["S"] for j in range(q["ny"] - 1))]
    shoulder, short = -q["left"] + q["lap"] + 2 * q["clear"] - run - .4, math.inf
    for k in range(4 * run + 1):
        a, b = q["left"] + k / 4, shoulder + k / 4
        touch = [x for lo, hi in rests for x in (max(lo, a), min(hi, b)) if max(lo, a) < min(hi, b)]
        short = min(short, max(touch) - min(touch))
    return short


def space(q, error=.1, layer=.05, tilt=True):
    """Every bound of Theorem 2 for a real size. tilt=False leaves no room above the bars. The last two entries are the drift without and with the largest turn."""
    is_flush = "Hx" in q
    s = SHAPE["flush" if is_flush else "drawers"]
    run, p = (q["m"] - 1) * q["pitch"], q["clear"] + 2 * error
    whole, above, rise = rooms(q, error, layer) if tilt else (0.0, 0.0, 0.0)
    long_u, long_l, beyond = guides(q)
    long_u, long_l = long_u - 2 * error, long_l - 2 * error
    reach = run / 2 + (q["lane"] - q["pin"]) / 2 + 2 * error
    far_x, far_y = (q["ny"] - 1) / 2 * q["S"], (q["nx"] - 1) / 2 * q["S"]
    wide_u, wide_l = q["B"] - 2 * error, q.get("D", q["B"]) - 2 * error
    thick_u, thick_l = q["high"] - 2 * layer, s["low"] - 2 * layer

    # Stretches that lie between floor and ceiling, whatever the slides are. Two millimetres for corners.
    if is_flush:
        flat_u = 2 * q["Hx"] - run / 2 - (6 + q["grip"] + q["slip"]) - 2         # from the last hook of the lid to the end of a bar
        flat_l = min(2 * far_y + q["B"], q["Hy"] - run / 2 + far_y + q["B"] / 2) - 2
        roof = wide_l
        turn = 2 * (q["grip"] + 2 * error) / (2 * q["Hx"] - 12.5 - q["grip"] - q["slip"])
        lean = rise / (2 * q["Hy"] - 5.5 - 5)
    else:
        flat_u = held(q) - 2
        flat_l = 2 * q["end"] - run - 2
        # An open upper drawer ends above the first lower drawer and covers only part of its width.
        roof = wide_l - max(0.0, q["left"] + run + far_x + q["D"] / 2) - 1
        turn = lean = 0.0
    nod_u, roll_u = tilts(flat_u, wide_u, thick_u, above)
    nod_l, roll_l = tilts(flat_l, roof, thick_l, whole)

    # Lower bar: k across, l along, n up. Tray axes e.
    yaw_l = 2 * p / long_l
    l2 = root(yaw_l, nod_l)
    k2 = (yaw_l + nod_l * roll_l) / l2
    k1 = root(k2, roll_l)
    n2 = (nod_l + yaw_l) / l2
    lean_x = (roll_l + k2 * n2) / k1                                             # |n . e1|
    lean_y = (nod_l + yaw_l * lean_x) / l2                                       # |n . e2|
    n3 = root(lean_x, lean_y)
    cos_l = root(turn, lean) * l2 - turn * yaw_l - lean * nod_l                  # f2 . l
    lean_f = lean_y + turn * lean_x + lean                                       # |f2 . n|

    # Upper bar: u along, v across, w up. Lid axes f, which guide it.
    yaw_u = 2 * p / long_u
    nod_f, roll_f = nod_u + lean, roll_u + lean
    side = turn + nod_f * lean                                                   # |u . e2| without its own turn
    u1 = root(side + yaw_u, nod_u)
    w3 = root(nod_u, roll_u)
    uf, wf = root(yaw_u, nod_f), root(nod_f, roll_f)
    cross_f = (yaw_u + nod_f * roll_f) / uf                                      # |v . f1|
    lean_w = (roll_f + cross_f * (nod_f + yaw_u * roll_f) / uf) / root(cross_f, roll_f)   # |w . f2|

    # The plane of the upper bar in which pin and wall are compared, this far above its lower face.
    plane = max(s["bevel"] + wide_u / 2 * lean_w, s["slope"]) + layer
    if is_flush:
        plane = max(plane, rise + layer + s["foot"] + .05)
    slack = thick_l * (1 - n3) + (thick_u - plane) * (1 - w3)
    extra = wide_l / 2 * (roll_l * (1 / k1 - 1) + k2 * n2 / k1)
    arm = (whole + plane + max(s["shoulder"], s["crest"] - q["lift"] + 2 * layer) + slack + extra) / n3
    if thick_l - 2 * s["shoulder"] < whole + wide_l * lean_x + s["crest"]:
        raise ValueError("too much room above the bars for this proof")
    # Above its straight shaft the pin of Drawers gets thinner by half a millimetre per millimetre, for 0.6 mm.
    shaft = q["lift"] + q["high"] - (0 if is_flush else 1.8)
    over = (whole + plane + slack) / n3 + q["pin"] / 2 * (lean_x + roll_u) - shaft
    if over > .6:
        raise ValueError("the pin is too short for this proof")
    thin = max(0.0, over / 2)

    tilt_x = arm * lean_x
    fixed = (p + tilt_x + far_x * (1 - u1)) / u1 + reach * (side + nod_u * roll_u) / u1 ** 2
    bend = reach * max(roll_f, yaw_u) ** 2 / (uf * (uf + wf))
    height = (whole + slack + plane * (1 - n3)) / (2 * n3)
    tilt_y = height * lean_f
    still = p + far_y * (1 - cos_l) + tilt_y + bend
    # Turning an upper bar moves a pin along x by reach * turn. In exchange the bar leaves the wall at the pin.
    ends = [(fixed, still)]
    if beyond:
        ends.append((fixed + reach * yaw_u / u1 ** 2, still + (beyond + p + tilt_x) * yaw_u))
    else:
        depth = q["Hx"] - far_x - reach - 2.5 - (p + tilt_x + turn * (far_y + reach) + 1)
        ends.append((fixed + reach * yaw_u / u1 ** 2, still - depth * yaw_u))
    return dict(play=p, room=whole, nod_lower=nod_l, roll_lower=roll_l, nod_upper=nod_u, roll_upper=roll_u,
                lean=lean_x, yaw_upper=yaw_u, yaw_lower=yaw_l, lid_turn=turn, lid_lean=lean, plane=plane, arm=arm,
                tilt_x=tilt_x, tilt_y=tilt_y, thin=thin, u1=u1, reach=reach, ends=ends)


def margin(q, error=.1, layer=.05, ends=None, thin=None):
    """How much further every pin may drift, along x and y alike, before the guarantee ends."""
    if ends is None:
        found = space(q, error, layer)
        ends, thin = found["ends"], found["thin"]
    good = lambda t: all(blocked(q, x + t, y + t, error, thin or 0.0) for x, y in ends)
    return last(good, -q["pitch"], q["pitch"])


# ---- Turns ------------------------------------------------------------------

def only_side_play(q, error=0.0):
    """Side play at which the cheat by shifting alone begins, for mazes without a round home place."""
    lam, r, rho = q["lane"] / 2, q["pin"] / 2, q["soft"]
    return q["pitch"] / 2 - lam - rho + (rho + r - 2 * error) / math.sqrt(2)


def turning(q, play, error=0.0):
    """Theorem 3, for bars in guides that do not turn themselves. Both conditions, as what is left of each side.

    gain, loss: along x a pin gains gain * T when its upper bar turns by T, along y it loses loss * T.
    lose, rise: along x it loses lose * S when its lower bar turns by S, along y it gains rise * S.
    """
    run = (q["m"] - 1) * q["pitch"]
    reach = run / 2 + (q["lane"] - q["pin"]) / 2 + 2 * error
    far_x, far_y = (q["ny"] - 1) / 2 * q["S"], (q["nx"] - 1) / 2 * q["S"]
    if "Hx" not in q:
        raise ValueError("in Drawers the first crossing lies outside its guide")
    long_u, long_l, _ = guides(q)
    most_u, most_l = 2 * play / (long_u - 2 * error), 2 * play / (long_l - 2 * error)
    deep_u = q["Hx"] - far_x - reach - 2.5 - play                                # from a pin to the end of the guide
    deep_l = q["Hy"] - far_y - reach - 2.5 - play
    a = q["pitch"] - q["lane"] / 2 - q["soft"]
    a = q["pitch"] / 2 + play - a
    gain, loss = reach + (far_x + play) * most_u / 2, deep_u - reach * most_u / 2
    lose, rise = deep_l, far_y * most_l / 2
    return dict(upper=2 * a * (loss - gain) - (gain ** 2 + loss ** 2) * most_u,
                lower=2 * a * (lose - rise) - (lose ** 2 + rise ** 2) * most_l,
                gain=gain, loss=loss, lose=lose, rise=rise, most_u=most_u, most_l=most_l)


def still(clear, **more):
    """A Flush 2x2 without a home place whose side play alone varies."""
    return flush(2, 2, 5, **{**dict(clear=clear, lane=7, pin=5.4, lift=.4, grip=.35, socket=0), **more})


def cheat_gap(play, lid=0.0, lean=0.0, steps=400):
    """Smallest gap between pins and walls while the four bars of the ring pass from one legal position to the other.

    Every maze has five rows and one closed place inside a square of four. The pins of the two lower bars
    pass between the two last and between the two first rows, far from the middle line of the mazes. lid is the turn of the
    lid while they pass, lean a further shift of every pin from the roll of its lower bar. Negative means a collision.
    """
    q = still(.35)
    pitch, r, lam, rho = q["pitch"], q["pin"] / 2, q["lane"] / 2, q["soft"]
    k, slack, far = pitch - lam - rho, lam - r, q["S"] / 2
    rows = (pitch, -2 * pitch)                                                    # row 0 of each lower bar, from the middle of the maze
    # Share of a step that each pair of bars has made, and how far both pairs lean aside.
    c = play / pitch
    way = [(0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (c, 0, 1, 0, 1), (c, c, 1, 1, 1), (1 - c, 1 - c, 1, 1, 1), (1 - c, 1, 1, 0, 1), (1, 1, 0, 0, 0), (1, 1, 0, 0, 0)]
    low = math.inf
    for one, two in zip(way, way[1:]):
        for n in range(steps + 1):
            s, t, side, up, turned = (a + (b - a) * n / steps for a, b in zip(one, two))
            psi = lid * turned
            co, si = math.cos(psi), math.sin(psi)
            for i in (0, 1):
                x = pitch * (s if i == 0 else 1 - s)                              # where upper bar i stands for, from stop 0
                for j in (0, 1):
                    y = rows[j] + pitch * (1 - t if i >= 0 and j == 0 else t)     # the same for lower bar j
                    out = (1 if j == 0 else -1) * (play + lean) * side
                    # upper bar 0 has its closed places at row 0, upper bar 1 at row 1 of each lower bar
                    off = (1 if i == 0 else -1) * play * up
                    slide = (y + far * (1 if j else -1) * si) / co
                    px, py = (1 if j else -1) * far + out, (1 if i == 0 else -1) * far + slide
                    sx = (1 if i == 0 else -1) * far * si - x
                    u = px * co + py * si - sx - (1 if j else -1) * far
                    v = -px * si + py * co - (1 if i == 0 else -1) * far + off
                    shut = (0 if j == 0 else pitch, rows[j] + (0 if i == 0 else pitch))
                    a, b = abs(u - shut[0]), abs(v - shut[1])
                    low = min(low, math.hypot(max(0, a - k), max(0, b - k)) - rho - r, u + slack, pitch + slack - u,
                              v - rows[j] + slack, rows[j] + pitch + slack - v)
    return low


def roll_gain(q, error=0.0, layer=0.0):
    """How far a rolled lower bar carries its pin aside at the lowest level of the wall, beyond the side play. Attained."""
    s, e = SHAPE["flush"], error
    wide, thick = q["B"] - 2 * e, s["low"] - 2 * layer
    room = rooms(q, e, layer)[0]
    tilt = last(lambda a: wide * math.sin(a) + thick * math.cos(a) <= thick + room, 0, .3)
    k, n = math.cos(tilt), math.sin(tilt)
    middle = wide / 2 * n + thick / 2 * k                                         # height of the middle of the bar
    level = thick + room + s["bevel"] + layer                                     # the lower edge of the wall of the maze
    shift = wide / 2 - wide / 2 * k - (thick / 2 - s["shoulder"]) * n             # until an edge meets its wall
    return shift + (level - middle) * n / k - (q["pin"] / 2) * (1 / k - 1)


# ---- Bending ----------------------------------------------------------------

# Published values for solid printed bars, in MPa. bend: the smallest flexural modulus over three print directions.
# tear: tensile stress at break of bars printed upright, so that layers are pulled apart. Poisson numbers are assumed.
MATERIAL = {"PLA": dict(bend=2740, tear=33.1, poisson=.35), "PETG": dict(bend=1489, tear=19.0, poisson=.38)}


def bending(q, push=100, material="PLA", strut=2.4, wall=None):
    """How far a pin gives at the middle height of the maze, and how far a tongue of maze wall gives. Engineering arithmetic.

    The pin is a short beam with shear. In Flush it stands on four struts at 45 degrees that end in the frame of
    the bar, in Drawers on a thick deck. wall: how far a wall gives, as a length divided by push / (modulus * height
    of the bar). Without it a straight tongue of three places is taken, with its root clamped.
    """
    m = MATERIAL[material]
    e, g, nu = m["bend"], m["bend"] / 2 / (1 + m["poisson"]), m["poisson"]
    r, arm, low = q["pin"] / 2, q["lift"] + q["high"] / 2, 7
    area, inert = math.pi * r ** 2, math.pi * r ** 4 / 4
    kappa = 6 * (1 + nu) / (7 + 6 * nu)                                           # Cowper, round section
    pin = push * arm ** 3 / (3 * e * inert) + push * arm / (kappa * g * area)
    if "Hx" in q:
        long = q["W"] / 2 * math.sqrt(2) - r
        up, side = strut * low ** 3 / 12, low * strut ** 3 / 12
        twist = low * strut ** 3 / 3 * (1 - .63 * strut / low)                    # Saint-Venant, narrow rectangle
        slide = push / (2 * (e * strut * low / long + 12 * e * side / long ** 3))
        rock = 2 * e * up * (4 / long + 12 * r / long ** 2 + 12 * r ** 2 / long ** 3) + 2 * g * twist / long
        lever = arm + low / 2
    else:                                                                         # a stiff round foot on a deep body
        slide, rock, lever = push * (2 - nu) / (8 * g * r), 8 * g * r ** 3 / (3 * (1 - nu)), arm
    foot = slide + push * lever ** 2 / rock
    if wall is None:
        broad, span = 2 * q["pitch"] - q["lane"], 2 * q["pitch"] + q["lane"] / 2
        wall = 4 * (span / broad) ** 3 + span * 2 * (1 + nu) * 1.2 / broad
    give = wall * push / (e * q["high"])
    stress = push * arm / (inert / r)
    return dict(pin=pin, foot=foot, wall=give, total=pin + foot + give, stress=stress, breaks=push * m["tear"] / stress)


# Largest give of a maze wall in the finished kits, from crossbar_walls.py: with the long rims of the bar held, and free.
WALL = {"flush": (157.1, 328.8), "drawers": (43.8, 128.1)}
KITS = [("Flush 2x2, 5 stops", flush, (2, 2, 5)), ("Drawers 2x3, 4 stops", drawers, (2, 3, 4))]
SIZES = KITS + [("Flush 3x3, 5 stops", flush, (3, 3, 5)), ("Flush 4x4, 5 stops", flush, (4, 4, 5)),
                ("Drawers 3x3, 4 stops", drawers, (3, 3, 4)), ("Drawers 4x4, 5 stops", drawers, (4, 4, 5))]


def shares(q, error):
    """Margin without tilt, what tilt takes, and what is left, for stiff parts."""
    ends = space(q, error, tilt=False)["ends"]
    flat, left = margin(q, error, ends=ends), margin(q, error)
    return flat, flat - left, left


def tables():
    out = ["| Size | Dimensions | Error | Play on each side | Roll of a lower bar | Tilt moves a pin by | Margin without tilt | Tilt takes | Margin left, stiff parts | In the earlier note |",
           "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |"]
    for name, make, size in SIZES:
        for which, settings in (("now", {}), ("better", BETTER[make])):
            for error in (.1, .2):
                q = make(*size, **settings)
                s, (flat, tilt, left) = space(q, error), shares(q, error)
                out.append("| %s | %s | %.1f | %.2f | %.1f° | %.2f, %.2f | %.2f | %.2f | %.2f | %.2f |" % (
                    name, which, error, s["play"], math.degrees(math.asin(s["roll_lower"])), s["tilt_x"], s["tilt_y"], flat, tilt, left, margins(q, error)["cheat"]))
    out += ["", "| Kit | Dimensions | Material | Pin and foot, 50 N | Wall, 50 N | Margin left, 50 N | Margin left, 100 N | Push that uses up the margin | Push that tears a pin |",
            "| --- | --- | --- | --- | --- | --- | --- | --- | --- |"]
    for name, make, size in KITS:
        for which, settings in (("now", {}), ("better", BETTER[make])):
            for material in MATERIAL:
                q = make(*size, **settings)
                left = margin(q, .1)
                held, free = (bending(q, 50, material, wall=w) for w in WALL[make.__name__])
                out.append("| %s | %s | %s | %.2f | %.2f to %.2f | %.2f to %.2f | %.2f to %.2f | %.0f to %.0f N | %.0f N |" % (
                    name, which, material, held["pin"] + held["foot"], held["wall"], free["wall"], left - free["total"], left - held["total"],
                    left - 2 * free["total"], left - 2 * held["total"], 50 * left / free["total"], 50 * left / held["total"], held["breaks"]))
    return out


if __name__ == "__main__":
    print("\n".join(tables()))
