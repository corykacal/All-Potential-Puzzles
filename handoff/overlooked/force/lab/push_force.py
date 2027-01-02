"""Does a pushed part move, how hard must the finger push, and can a whole box jam?

Stiff parts, slow motion, Coulomb friction. research/background/push_force.md has the model and the proofs.

    plate(length=16, width=70, gap=.3, handle=30, friction=.5)
        one part in a straight guide: moves, may stick or jams, and the smallest changes that help
    slope(rise=1, run=2, friction=.5)
        force on a driving part for each newton on the part that it drives through a sloped face
    row([1, 1, 1], slope(1, 2, .5)) and most_parts(...)
        force on the first of several parts that drive each other
    box(moves, friction)
        a whole puzzle from a list of its moves: free of jams or not, and one force that is enough
    plates_on_rods(plates, rods, cube, gap, friction)
        the plates of proofs/PlatesOnRods.lean

`largest_push` is the independent check. It knows only contact points, friction and balance, and asks a
linear program for the largest push that the contacts can still hold.

    python -B lab/push_force.py length=16 width=70 gap=.3 handle=30 friction=.5 rise=1 run=2
"""
from itertools import product
from math import atan, cos, degrees, hypot, inf, log, pi, radians, sin, sqrt, tan
import sys

FINGER, THUMB = 11.0, 23.0  # newtons, the most that MIL-STD-1472G asks of one finger and of a thumb on a push button


# ---- One part in a straight guide ---------------------------------------------------------------

def grip(length, width, gap=0.0, kind="block"):
    """Distance along the guide between the two corners that a leaning part touches.

    block   a short block inside a long channel. Leaning costs it length
    sleeve  a short sleeve on a long rail, or a short frame around a long bar. Leaning gains length
    drawer  half in, half out. length is how deep it is inside. The gap does not matter to first order
    width   of the inner one of the two. gap is the air on each side. 0 means that nothing guides the part
    """
    lost = {"block": 1, "sleeve": -1, "drawer": 0}[kind] * 4 * gap * (width + gap)
    return sqrt(max(0.0, length * length - lost))


def plate(length, width, handle, friction, gap=0.0, load=1.0, load_at=0.0, kind="block"):
    """Push at distance `handle` from the middle line. The load resists at distance `load_at` on the other side.

    critical  the friction at which this push stops working
    reach     how far from the middle line a finger may push
    move      the least length that makes this push work. sure: and that no squeeze can hold
    """
    g, across = grip(length, width, gap, kind), width + (2 * gap if kind == "block" else 0)
    need, squeeze = 2 * friction * handle, friction * across
    lost = length * length - g * g if g else 4 * gap * (width + gap)
    ratio = (g + 2 * friction * load_at) / (g - need) if g > need else inf
    return dict(verdict="jams" if g <= need else "may stick" if g < squeeze else "moves",
                grip=g, ratio=ratio, push=ratio * load if load else 0.0, critical=g / (2 * handle) if handle else inf,
                reach=g / (2 * friction) if friction else inf,
                move=sqrt(max(0.0, need * need + lost)), sure=sqrt(max(0.0, max(need, squeeze) ** 2 + lost)))


# ---- One part drives another --------------------------------------------------------------------

def leverage(ahead, across, length, friction):
    """How many times a sideways push counts as pressure on the guide. It acts `ahead` of the guide's middle."""
    return max(1.0, abs(2 * ahead + friction * across) / length)


def slope(rise, run, friction, follower=1.0, driver=1.0):
    """Push on the driver for a load of one. The driven part moves `rise` while the driver moves `run`, at a right angle.

    follower and driver are the leverages of the sideways pushes on the two guides.
    """
    u = friction
    room = (run - u * rise) - u * follower * (rise + u * run)
    return ((rise + u * run) + u * driver * (run - u * rise)) / room if room > 1e-12 else inf


def steepest(friction, follower=1.0):
    """Largest rise for a run of one that still drives the other part."""
    u = friction
    return max(0.0, (1 - follower * u * u) / (u * (1 + follower))) if u else inf


def work_factor(friction, turn=90.0, guides=True):
    """Work that goes in for each unit that comes out, with the best possible face, when the motion turns by `turn` degrees."""
    y = tan(radians(turn) / 2) * (friction if guides else tan(atan(friction) / 2))
    return ((1 + y) / (1 - y)) ** 2 if y < 1 else inf


def row(drags, ratio):
    """Push on the first of several parts. Each has its own drag and drives the next one at `ratio`."""
    push = 0.0
    for drag in reversed(drags):
        push = drag + (ratio * push if push else 0.0)
    return push


def most_parts(ratio, drag, budget=FINGER):
    """How many equal parts one push moves before it needs more than the budget."""
    push, n = drag, 0
    while push <= budget * (1 + 1e-12):
        n += 1
        push = drag + ratio * push
        if n == 10 ** 6:
            return inf
    return n


def tree(part):
    """Push on a part (drag, [(ratio, part), ...]) that drives all parts in its list."""
    drag, driven = part
    return drag + sum(ratio * tree(next) for ratio, next in driven)


# ---- A whole box --------------------------------------------------------------------------------

def box(moves, friction):
    """Moves are dictionaries with the arguments of plate(), a name, and `drives`, a list of (ratio, part) as in tree().

    Free of jams means that one force makes every move, from every arrangement and however the parts leaned before.
    """
    bad, force = [], 0.0
    for move in moves:
        about = {k: v for k, v in move.items() if k not in ("name", "drives", "load")}
        r = plate(friction=friction, load=tree((move.get("load", 1.0), move.get("drives", []))), **about)
        if r["verdict"] != "moves" or r["push"] == inf:
            bad.append((move.get("name", ""), r))
        force = max(force, r["push"])
    return dict(free=not bad, force=force if not bad else inf, bad=bad)


def plates_on_rods(plates, rods, cube=3.0, gap=0.3, friction=.5):
    """The widest plate of the box in PlatesOnRods.lean. It is one cube thick and moves across its own plane."""
    wide = cube * (8 * rods + 1 + plates) - 2 * gap  # plate i is 8 M + 2 + i cubes wide, i < plates
    r = plate(cube - 2 * gap, wide, wide / 2, friction, gap)
    return dict(width=wide, thickness=cube - 2 * gap, **r)


# ---- The independent check: a linear program over contact forces ---------------------------------

def largest_push(bodies, contacts, loads, push, sliding=False):
    """Largest P for which all bodies can stand still. None if they cannot, inf if every push can be held.

    contacts  (body, other, (x, y), (nx, ny), friction). n points into `body`. other is None for the fixed box
    loads     (body, (x, y), (fx, fy))
    push      (body, (x, y), (dx, dy)), a force of P times the direction
    sliding   every contact rubs with its full friction along a sixth entry (tx, ty). Gives the least and largest P
    """
    from scipy.optimize import linprog
    size = 1 + 2 * len(contacts)
    balance, right, limit = [[0.0] * size for _ in range(3 * bodies)], [0.0] * (3 * bodies), []

    def add(body, where, force, column, sign=1):
        if body is None:
            return
        for k, value in enumerate((force[0], force[1], where[0] * force[1] - where[1] * force[0])):
            if column is None:
                right[3 * body + k] -= value
            else:
                balance[3 * body + k][column] += sign * value
    add(*push, 0)
    for load in loads:
        add(*load, None)
    for k, (body, other, where, normal, friction, *way) in enumerate(contacts):
        n, t, tangent = 1 + 2 * k, 2 + 2 * k, way[0] if way else (-normal[1], normal[0])
        for target, sign in ((body, 1), (other, -1)):
            add(target, where, normal, n, sign)
            add(target, where, tangent, t, sign)
        for a, b in ((-friction, 1), (-friction, -1)) + (((friction, -1),) if sliding else ()):
            line = [0.0] * size
            line[n], line[t] = a, b
            limit.append(line)
    bounds = [(0, None)] + [(0, None), (None, None)] * len(contacts)

    def solve(sign):
        r = linprog([sign] + [0.0] * (size - 1), A_ub=limit, b_ub=[0.0] * len(limit), A_eq=balance, b_eq=right,
                    bounds=bounds, method="highs")
        return inf if r.status == 3 else None if r.status else r.x[0]
    return (solve(1.0), solve(-1.0)) if sliding else solve(-1.0)


def corners(body, middle, way, length, across, friction, slide=False):
    """The pairs of guide corners that a part with a little air can lean on, as lists of contacts."""
    (x, y), (a, b) = middle, way
    at = {(s, t): ((x + s * length / 2 * a - t * across / 2 * b, y + s * length / 2 * b + t * across / 2 * a), (t * b, -t * a))
          for s, t in product((1, -1), repeat=2)}
    pairs = [((1, 1), (-1, -1)), ((1, -1), (-1, 1)), ((1, 1), (-1, 1)), ((1, -1), (-1, -1))]
    rub = [(-a, -b)] if slide else []
    return [[(body, None, *at[p], friction, *rub) for p in pair] for pair in pairs]


def plate_limit(length, across, handle, friction, load=1.0, load_at=0.0, sliding=False):
    """The linear program for one plate that leans on two corners `length` apart along and `across` apart across its guide."""
    found = [largest_push(1, c, [(0, (0, -load_at), (-load, 0))], (0, (0, handle), (1, 0)), sliding)
             for c in corners(0, (0, 0), (1, 0), length, across, friction, sliding)]
    if sliding:
        found = [f for f in found if f[0] is not None]
        return (min(f[0] for f in found), max(f[1] for f in found)) if found else None
    return max((f for f in found if f is not None), default=None)


def row_limit(drags, friction, face=45.0, turn=90.0, same=True, length=8.0, across=4.0, ahead=0.0, sliding=False):
    """The linear program for parts that drive each other through sloped faces. The motion turns by `turn` degrees each time.

    face   angle in degrees between the driver's path and the push of the face without friction. 45 is a slope of 45
           degrees at a right angle. At a right angle the slope is rise/run = 1/tan(face)
    same   every turn goes the same way, so both neighbours press a part against the same wall. Otherwise the turns
           alternate, as in a staircase, and the neighbours press against opposite walls
    ahead  how far ahead of the middle of its guide a part is driven
    sliding  give the push that keeps everything moving instead of the largest push that can be held
    """
    angle, ways, at, contacts = 0.0, [(1.0, 0.0)], [(0.0, 0.0)], []
    for k in range(len(drags) - 1):
        side = 1 if same or k % 2 == 0 else -1
        where, n = at[-1], angle + side * radians(face)
        angle += side * radians(turn)
        ways.append((cos(angle), sin(angle)))
        fast, slow = cos(radians(turn - face)), cos(radians(face))  # speeds of driver and driven part, up to a factor
        rub = tuple(fast * u - slow * v for u, v in zip(ways[-2], ways[-1]))
        rub = [tuple(r / hypot(*rub) for r in rub)] if sliding else []
        contacts.append((k + 1, k, where, (cos(n), sin(n)), friction, *rub))
        at.append((where[0] - ahead * ways[-1][0], where[1] - ahead * ways[-1][1]))
    loads = [(k, at[k], (-d * a, -d * b)) for k, (d, (a, b)) in enumerate(zip(drags, ways))]
    best = None
    for choice in product(*(corners(k, at[k], ways[k], length, across, friction, sliding) for k in range(len(drags)))):
        found = largest_push(len(drags), contacts + [c for pair in choice for c in pair], loads, (0, at[0], ways[0]), sliding)
        found = found[1] if sliding else found
        if found is not None and (best is None or found > best):
            best = found
    return best


def main(words):
    given = dict(word.split("=", 1) for word in words)
    friction = float(given.pop("friction", .5))
    rise, run = given.pop("rise", None), given.pop("run", None)
    if "length" in given:
        about = {k: v if k == "kind" else float(v) for k, v in given.items()}
        r = plate(friction=friction, **about)
        print(f"{r['verdict']}. The corners are {r['grip']:.1f} mm apart. Push within {r['reach']:.1f} mm of the middle line,"
              f" or make the guide {r['move']:.1f} mm long ({r['sure']:.1f} mm to rule out a squeeze).")
        print(f"Push for each newton of load: {r['ratio']:.2f}. This push stops working at friction {r['critical']:.2f}.")
    if rise and run:
        r = slope(float(rise), float(run), friction)
        print(f"Slope: {'locks' if r == inf else f'{r:.2f} N for each newton'}. The steepest slope that drives is"
              f" {degrees(atan(steepest(friction))):.0f} degrees. Every slope costs {work_factor(friction):.1f} times the work.")


if __name__ == "__main__":
    main(sys.argv[1:] or __doc__.split("push_force.py ")[-1].split("\n")[0].split())
