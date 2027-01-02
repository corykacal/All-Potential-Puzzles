# Missing: the note tolerance.md with the model and the proofs.
"""Can a crossed-bar puzzle be cheated, and will it jam? Both margins in millimetres.

Upper bars slide along x and carry the mazes. Lower bars slide along y and carry
one pin per maze. Every bar has some play in its channel, and every printed
surface is a little off. tolerance.md has the model and the proofs.

    q = drawers(3, 3, 4)             or flush(2, 2, 5, clear=.5), or what frame()
                                     of the parts files returns, read from JSON
    margins(q, error=.1)["cheat"]    how far every pin may still drift before a
                                     forbidden place could open
    margins(q, error=.1)["jam"]      the gap that is left where parts fit tightest

From another language:  echo '{"q": {...}, "error": 0.1}' | python tolerance.py -
Without arguments it prints the table for real sizes.
"""
import json
import math
import sys

FLUSH = dict(pitch=9, lane=7, pin=5.4, soft=1.8, socket=5, rim=4, rib=8, edge=14, strip=12.5,
             clear=.35, lift=.4, high=6, grip=.35)
DRAWERS = dict(pitch=9, lane=7, pin=5.4, soft=1.8, rim=4, rib=3, slim=4, clear=.35, lift=.4, high=5,
               lap=3.45, wall=3.65)


def flush(nx, ny, m, **settings):
    """Sizes of a Flush with nx upper bars, ny lower bars and m stops, as in flush-parts.js."""
    if m % 2 == 0:
        raise ValueError("Flush needs an odd number of stops, because home is the middle one")
    more = settings.get("clear", FLUSH["clear"]) - FLUSH["clear"]  # every other gap follows clear
    gaps = dict(lift=more, lane=more, pin=-more, socket=more / 2, grip=more)
    q = {**FLUSH, **{k: FLUSH[k] + gaps[k] for k in gaps}, **settings, "nx": nx, "ny": ny, "m": m}
    q["W"] = (m - 1) * q["pitch"] + q["lane"]
    q["B"] = q["W"] + 2 * q["rim"]
    q["S"] = q["B"] + q["rib"] + 2 * q["clear"]
    q["Hx"] = (ny - 1) / 2 * q["S"] + q["W"] / 2 + (m - 1) / 2 * q["pitch"] + 1 + q["strip"]
    q["Hy"] = (nx * q["S"] - q["rib"]) / 2 + q["edge"]
    q["slip"] = q["pitch"]
    return q


def drawers(nx, ny, m, **settings):
    """Sizes of a Drawers with nx upper drawers, ny lower drawers and m stops, as in drawers-parts.js."""
    q = {**DRAWERS, **settings, "nx": nx, "ny": ny, "m": m}
    q["run"] = (m - 1) * q["pitch"]
    q["W"] = q["run"] + q["lane"]
    q["B"] = q["W"] + 2 * q["rim"]
    q["D"] = q["B"] - q["slim"]
    q["S"] = q["B"] + q["rib"] + 2 * q["clear"]
    q["left"] = -((ny - 1) / 2 * q["S"] + q["run"] / 2 + q["W"] / 2 + q["rim"])
    q["X"] = -q["left"] + q["lap"] + 2 * q["clear"] + q["wall"]
    q["end"] = (nx - 1) / 2 * q["S"] + q["B"] / 2
    q["y0"] = -q["end"] - q["run"] - 1 - 2 * q["clear"]
    return q


def guides(q):
    """Shortest stretch over which walls hold an upper and a lower bar, and how far a pin can lie outside the first.

    Round corners are left out, and one more millimetre, because the two sides of
    a turned bar do not end at the same place.
    """
    run = (q["m"] - 1) * q["pitch"]
    if "Hx" in q:  # Flush. Home is the middle, and the bars are as long as the frame.
        return 2 * q["Hx"] - run / 2 - 3, 2 * q["Hy"] - run / 2 - 3, 0.0
    # Drawers. An open upper drawer is held from the first post between two lower drawers to the
    # outside of the right wall, an open lower drawer from the front of the cabinet to its own back.
    first = -(q["ny"] - 2) / 2 * q["S"] - (q["S"] - q["D"]) / 2 + q["clear"] + 1
    return q["X"] - first, q["end"] - run - q["y0"] - 2.5, first + (q["ny"] - 1) / 2 * q["S"]


def drift(q, error=0.0, layer=0.0, scale=0.0):
    """How far a pin can be from the place its two bars stand for, along x and along y.

    error  how far a printed side can be off. layer: the same for heights
    scale  how much more one part shrank than another, for instance .001
    """
    run, play = (q["m"] - 1) * q["pitch"], q["clear"] + 2 * error
    upper, lower, beyond = guides(q)
    yaw, other = (math.atan(2 * play / (g - 2 * error)) for g in (upper, lower))
    grip = q.get("grip") or 0  # Flush: the lid guides the upper bars, and can turn on its hooks
    lid = math.asin(2 * (grip + 2 * error) / (2 * q["Hx"] - 12.5 - grip - q["slip"])) if grip else 0.0
    turn = yaw + lid
    if q["B"] / 2 * math.sin(max(yaw, other)) > .9:  # too loose for the millimetre that guides() leaves out
        return dict(dx=math.inf, dy=math.inf, turn=turn, thin=0.0)
    reach = run / 2 + (q["lane"] - q["pin"]) / 2 + 2 * error  # from the middle line of a maze to a pin
    far_x, far_y = (q["ny"] - 1) / 2 * q["S"], (q["nx"] - 1) / 2 * q["S"]
    # Tilt. All the room in the stack may lie above one lower bar. 1.05 covers sine and tangent.
    room = 2 * q["lift"] + .2 + grip + 6 * layer
    lean, tip, nod = (1.05 * room / (n - 2 * error) for n in (q.get("D", q["B"]), upper, lower))
    side = play + (room + q["high"] / 2 + .6) * lean  # of a pin at the height of the maze
    sway = play + (beyond + side) * math.tan(yaw) if beyond else play  # of the upper bar beside a pin
    dx = (side + reach * math.sin(turn) + far_x * (1 - math.cos(turn))) / math.cos(turn)
    dy = (sway / math.cos(lid) + side * math.tan(lid) + far_y * (1 / math.cos(lid) - math.cos(other))
          + reach * (1 / math.cos(turn) - 1))
    dx += (far_x + reach) * tip * max(tip, lean) + scale * far_x
    dy += room / 2 * nod + far_y * nod * nod / 2 + reach * lean * lean / 2 + scale * far_y
    # Above its shaft a pin gets thinner by half a millimetre per millimetre. Only Drawers is that short.
    shaft = q["lift"] + q["high"] - (0 if "Hx" in q else 1.8)
    return dict(dx=dx, dy=dy, turn=turn, thin=max(0.0, (room + q["high"] / 2 - shaft) / 2))


def blocked(q, dx, dy, error=0.0, thin=0.0):
    """True when a pin that is off by dx and dy can never be nearest to a closed place. The cover condition."""
    half, r, lam, rho = q["pitch"] / 2, q["pin"] / 2 - thin, q["lane"] / 2, q["soft"]
    k, bend = q["pitch"] - lam - rho, rho + r - 2 * error
    if k < 0 or rho < error or bend <= 0 or lam - r + 2 * error + max(dx, dy) >= half:
        return False

    def corner(a, b, g):
        return math.hypot(max(0, half + a - g), max(0, half + b - k)) < bend

    socket = q.get("socket") or 0
    if socket > lam:  # the round home place takes a bite out of the walls beside it
        wide = socket + rho
        if wide > math.sqrt(2) * (lam + rho) or max(dx, dy) >= half - socket + r - 2 * error:
            return False
        g = min(k, q["pitch"] - math.sqrt(max(0, wide * wide - k * k)))
        return corner(dx, dy, g) and corner(dy, dx, g)
    return corner(dx, dy, k)


def last(good, low, high):
    """Where good stops being true between low and high."""
    for _ in range(50):
        middle = (low + high) / 2
        low, high = (middle, high) if good(middle) else (low, middle)
    return low


def margins(q, error=.1, layer=.05, scale=0.0, friction=.35):
    """Both margins and what they are made of, in millimetres.

    cheat    further drift of every pin that is still harmless. Negative: nothing is promised
    jam      the smallest of the next three. Negative: parts may not fit
    channel  play that is left on each side of a bar in its channel
    lane     play that is left on each side of a pin in its lane
    height   play that is left above a bar
    push     how far from its middle line a bar can be pushed before friction locks it
    hold     guided length divided by the width of the bar. Above friction no push on its end locks it
    """
    d = drift(q, error, layer, scale)
    dx, dy = d["dx"], d["dy"]
    cheat = last(lambda t: blocked(q, dx + t, dy + t, error, d["thin"]), -q["pitch"], q["pitch"])
    far = (max(q["nx"], q["ny"]) - 1) / 2 * q["S"]
    gaps = dict(channel=q["clear"] - 2 * error, lane=(q["lane"] - q["pin"]) / 2 - 2 * error - scale * far,
                height=q["lift"] - 4 * layer)
    upper, lower, _ = guides(q)
    return dict(cheat=cheat, jam=min(gaps.values()), **gaps, dx=dx, dy=dy, turn=d["turn"],
                push=min(upper, lower) / (2 * friction), hold=min(upper / q["B"], lower / q.get("D", q["B"])))


def safe(make, size, error=.1, **settings):
    """The side clearances between which no bar binds in its channel and no pin cheats."""
    good = lambda c: margins(make(*size, **{**settings, "clear": c}), error)["cheat"] > 0
    return 2 * error, last(good, 0, 3)


SIZES = [("Flush", flush, (2, 2, 5)), ("Flush", flush, (3, 3, 5)), ("Flush", flush, (4, 4, 5)),
         ("Drawers", drawers, (3, 3, 4)), ("Drawers", drawers, (3, 3, 5)),
         ("Drawers", drawers, (4, 4, 4)), ("Drawers", drawers, (4, 4, 5))]
BETTER = {flush: dict(clear=.45, lane=7, pin=5.6, socket=4.8), drawers: dict(clear=.5)}


def table():
    """Lines of a table: both margins for every size, with the present and with better dimensions."""
    out = ["| Puzzle | Stops | Dimensions | Cheat, error 0.1 | Jam, error 0.1 | Cheat, error 0.2 | Jam, error 0.2 | Safe clearance, error 0.2 | Hold |",
           "| --- | --- | --- | --- | --- | --- | --- | --- | --- |"]
    for name, make, size in SIZES:
        for which, settings in (("now", {}), ("better", BETTER[make])):
            one, two = (margins(make(*size, **settings), e) for e in (.1, .2))
            low, high = safe(make, size, .2, **settings)
            out.append("| %s %dx%d | %d | %s | %.2f | %.2f | %.2f | %.2f | %.2f to %.2f | %.1f |" % (
                name, *size, which, one["cheat"], one["jam"], two["cheat"], two["jam"], low, high, one["hold"]))
    return out


if __name__ == "__main__":
    if sys.argv[1:] == ["-"]:
        print(json.dumps(margins(**json.load(sys.stdin))))
    else:
        print("\n".join(table()))
