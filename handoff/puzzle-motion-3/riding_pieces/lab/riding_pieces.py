#!/usr/bin/env python3
"""Hidden pieces that ride on switches or on each other.  Proofs in research/bars/riding_pieces.md.

A machine has k switches with places 0 (off) and 1 (on) and some hidden pieces.  A hidden piece slides on the room, on a
switch or on another hidden piece, its carrier, in a fixed direction.  Its place in the room is its own place plus the
places of everything below it, added as vectors.  If a rider moves in the direction of its carrier only the sum is seen
(along).  In another direction both are seen (across).  A rule between two pieces is a set of pairs of room places that
collide.  A rule of one piece with the room is a set of room places.  One step moves one piece by one place, and
everything that rides on it goes with it.

  three()            at least one of 3 switches, one rider with two places
  teams(k)           at least one of k, with ceil(2k/5) pieces that ride on switches, k >= 4
  hands(k)           at least one of k, with three hidden pieces, two of them riding side by side on the third
  plate()            at least one of 5, with two hidden pieces, one riding on the other
  clause_riders(..)  any list of clauses with at most three literals, one rider for each clause of three
  one_rider(k, n, along)  complete search for one hidden piece with n places
  solids()           the machine for three switches as blocks of unit cubes in a closed housing
  hand_solids(k)     the same for hands(k)
"""
import argparse
from itertools import combinations, product

ROOM = None
AXES = 3


class Machine:
    """carrier[h] is ROOM, ("x", j) for switch j or ("h", g) for a hidden piece g < h.  axis[h] and switch_axis[j] are
    directions 0, 1, 2.  hits(a, place a, b, place b) tells whether the pieces a and b collide."""

    def __init__(self, k, places, carrier, axis, switch_axis, pairs, room=(), names=None):
        self.k, self.places, self.carrier = k, list(places), list(carrier)
        self.axis, self.switch_axis = list(axis), list(switch_axis)
        self.pairs = {p: frozenset(s) for p, s in pairs.items() if s}
        self.room = {p: frozenset(s) for p, s in dict(room).items() if s}
        self.names = names

    def spots(self, pose):
        """Room places of all pieces as vectors."""
        k, out = self.k, {}
        for j in range(k):
            v = [0] * AXES
            v[self.switch_axis[j]] = pose[j]
            out["x", j] = tuple(v)
        for h, c in enumerate(self.carrier):
            v = list(out[c]) if c else [0] * AXES
            v[self.axis[h]] += pose[k + h]
            out["h", h] = tuple(v)
        return out

    def legal(self, pose):
        s = self.spots(pose)
        return not (any(s[a] in bad for a, bad in self.room.items())
                    or any((s[a], s[b]) in bad for (a, b), bad in self.pairs.items()))

    def poses(self):
        return [p for p in product(*[(0, 1)] * self.k, *map(range, self.places)) if self.legal(p)]


def faults(machine, allowed):
    """An independent test of exactness.  Returns the list of everything that is wrong."""
    k, wrong = machine.k, []
    poses = set(machine.poses())
    over = {}
    for p in poses:
        over.setdefault(p[:k], set()).add(p)
    for s in product((0, 1), repeat=k):
        if (s in over) != bool(allowed(s)):
            wrong.append(("setting", s))
    for s, here in over.items():
        start = min(here)
        seen, todo = {start}, [start]
        while todo:
            p = todo.pop()
            for i in range(k, len(p)):
                for d in (-1, 1):
                    q = p[:i] + (p[i] + d,) + p[i + 1:]
                    if q in here and q not in seen:
                        seen.add(q)
                        todo.append(q)
        if seen != here:
            wrong.append(("split", s))
        for j in range(k):
            t = s[:j] + (1 - s[j],) + s[j + 1:]
            if t in over and not any(p[:j] + (1 - p[j],) + p[j + 1:] in poses for p in here):
                wrong.append(("no flip", s, j))
    return wrong


# ------------------------------------------------------------------------------------------------ tables to rules

def spot(axis, own, below=None):
    v = list(below) if below else [0] * AXES
    v[axis] += own
    return tuple(v)


def riders(k, places, carrier, demand, clash=lambda h, a, g, b: False, names=None, lift=True):
    """Pieces that ride across on switches.  demand(h, own place, carrier on) is the set of switches that must be on.  Two
    pieces at clashing places collide, with lift only while both carriers are off."""
    sx = [1 if j in carrier else 2 for j in range(k)]
    pairs = {}
    for h, n in enumerate(places):
        for a, c in product(range(n), (0, 1)):
            at = spot(0, a, spot(1, c))
            for j in demand(h, a, c):
                pairs.setdefault((("h", h), ("x", j)), set()).add((at, spot(sx[j], 0)))
            for g in range(h):
                for b, d in product(range(places[g]), (0, 1)):
                    if clash(h, a, g, b) and not (lift and (c or d)):
                        pairs.setdefault((("h", h), ("h", g)), set()).add((at, spot(0, b, spot(1, d))))
    return Machine(k, places, [("x", c) for c in carrier], [0] * len(places), sx, pairs, names=names)


def three():
    """Switch 2 carries a rider with two places.  While 2 is off the rider needs 1 at one place and 3 at the other."""
    return riders(3, [2], [1], lambda h, a, c: () if c else ((0,), (2,))[a])


def teams(k, lift=True):
    """At least one of k >= 4 with m = ceil(2k/5) hidden pieces, each riding across on a switch of its own.  With all these
    carriers off the pieces form the two teams of research/bars/hidden_two_thirds.md for the other switches.  A piece whose
    carrier is on is out of reach of everything.  Without lift it can only stand at N freely, and the pieces still meet."""
    m = -(-2 * k // 5)
    if k < 4:
        raise ValueError("three switches have their own machine")
    base = k - m                                        # switches that carry nothing
    order = [list(range(0, m, 2)), list(range(1, m, 2))]
    names = {}
    for team in order:
        n = len(team)
        for i, h in enumerate(team, 1):
            chain = (["S"] if i >= 3 else []) + (["L"] if i >= 2 else []) + (["R"] if i < n else [])
            names[h] = (["P"] if m + i - 1 < base else []) + ["E"] + chain + ["N"]

    def demand(h, a, c):
        name = names[h][a]
        if c and (lift or name == "N"):
            return ()
        # switch h is the own switch of piece h, switch m+i is shared by the two pieces with number i+1 in their teams
        return ("closed",) if name == "N" and h >= base else (h,) if name == "N" else (m + h // 2,) if name == "P" else ()

    def clash(h, a, g, b):
        x, y = names[g][b], names[h][a]
        if h % 2 != g % 2:
            return x == y == "E"
        return (h - g, x, y) in ((2, "R", "L"), (4, "R", "S"))

    return riders(k, [len(names[h]) for h in range(m)], [base + h for h in range(m)], demand, clash,
                  [names[h] for h in range(m)], lift=lift)


def hands(k, comb=False):
    """Three hidden pieces for every k.  A base with two places carries two riders with k places each.  The left rider is
    in the locks when the base is left, the right one when it is right.  At place j in the locks a rider needs switch j.
    With comb there is a closed place between any two locks, which a rider passes only while it is out of the locks."""
    pitch = 1 + comb
    wide, pairs, room = pitch * (k - 1) + 1, {}, {}
    for side in (0, 1):
        for a in range(wide):
            at = spot(0, a, spot(1, side))
            if a % pitch:
                room.setdefault(("h", 1 + side), set()).add(at)
            else:
                pairs[("h", 1 + side), ("x", a // pitch)] = {(at, spot(2, 0))}
    return Machine(k, [2, wide, wide], [ROOM, ("h", 0), ("h", 0)], [1, 0, 0], [2] * k, pairs, room)


MAP = ((0, 0, 0), (1, 3, 2), (1, 1, 2))                 # four countries, every two with a common border


def plate(carried=True):
    """Two hidden pieces, one riding on the other.  The rider reaches the nine squares of MAP and needs the switch of its
    square.  With carried the lower piece rides on a fifth switch, which lifts the rider out of the map."""
    k = 4 + carried
    pairs = {}
    for a, b in product(range(3), repeat=2):
        # the fifth switch lifts along direction 2, the other four leave the map the other way
        pairs.setdefault((("h", 1), ("x", MAP[a][b])), set()).add(((a, b, 0), (0, 0, 0)))
    return Machine(k, [3, 3], [("x", 4) if carried else ROOM, ("h", 0)], [0, 1], [2] * k, pairs)


def clause_riders(n, clauses):
    """One rider for each clause of three literals.  A literal is (switch, value).  The rider sits on the switch of the
    middle literal.  While that literal is false it needs the first literal at place 0 and the last at place 1.  Clauses of
    two literals are collisions of two switches, and clauses of one are stops."""
    pairs, room, carrier, axis = {}, {}, [], []
    for clause in clauses:
        if len(clause) == 1:
            (i, a), = clause
            room.setdefault(("x", i), set()).add(spot(2, 1 - a))
        elif len(clause) == 2:
            (i, a), (j, b) = sorted(clause)
            pairs.setdefault((("x", i), ("x", j)), set()).add((spot(2, 1 - a), spot(2, 1 - b)))
        else:
            first, (mid, value), last = sorted(clause)
            h = len(carrier)
            carrier.append(("x", mid))
            axis.append(0)
            for own, (j, b) in enumerate((first, last)):
                pairs.setdefault((("h", h), ("x", j)), set()).add((spot(0, own, spot(2, 1 - value)), spot(2, 1 - b)))
    return Machine(n, [2] * len(carrier), carrier, axis, [2] * n, pairs, room)


def some(s):
    return any(s)


# ------------------------------------------------------------------------------------------------ complete searches

def one_rider(k, n, along, first=True):
    """All machines with one hidden piece of n places on switch 0 that are exact for "at least one of k".
    At a room place each other switch is free, needed on, needed off, or the place is closed.  Across, the 2n room places
    of the two rows are different.  Along, they are the n+1 places 0..n of one track.  Nothing else can matter, since two
    switches never collide when k >= 3.  Returns the machines as lists of room places, or the first one."""
    rest = k - 1
    kinds = [None] + [frozenset(s for s in product((0, 1), repeat=rest) if all(w == 2 or w == v for w, v in zip(want, s)))
                      for want in product((0, 1, 2), repeat=rest)]
    off = (0,) * rest
    settings = list(product((0, 1), repeat=rest))
    low = [t for t in kinds if t is None or off not in t]     # with the carrier off somebody else must be on

    def row_ok(row, want):
        for s in want:
            at = [i for i, t in enumerate(row) if t and s in t]
            if not at or at[-1] - at[0] + 1 != len(at):
                return False
        for s in want:
            for j in range(rest):
                t = s[:j] + (1 - s[j],) + s[j + 1:]
                if t in want and s < t and not any(c and s in c and t in c for c in row):
                    return False
        return True

    want0 = [s for s in settings if s != off]
    found = []
    rows = [r for r in product(low, repeat=n) if row_ok(r, want0)]
    if along:
        for r in rows:
            for top in kinds:
                both = r + (top,)
                if row_ok(both[1:], settings) and all(
                        any(both[i] and both[i + 1] and s in both[i] and s in both[i + 1] for i in range(n)) for s in want0):
                    found.append(both)
                    if first:
                        return found
        return found
    if not rows:
        return []
    for up in product(kinds, repeat=n):
        if row_ok(up, settings):
            for r in rows:
                if all(any(a and b and s in a and s in b for a, b in zip(r, up)) for s in want0):
                    found.append(r + up)
                    if first:
                        return found
    return found


# ------------------------------------------------------------------------------------------------ loops

def cells(points):
    """All filled cells on a set of integer points: a cell is given by its lowest corner and the directions it spans, and it
    is filled when all its corners are in the set."""
    points, out = set(points), []
    layer = {(p, ()) for p in points}
    while layer:
        out.append(layer)
        up = set()
        for p, dirs in layer:
            for i in range(dirs[-1] + 1 if dirs else 0, len(p)):
                q = p[:i] + (p[i] + 1,) + p[i + 1:]
                if (q, dirs) in layer:
                    up.add((p, dirs + (i,)))
        layer = up
    return out


def border(cell):
    p, dirs = cell
    for t, i in enumerate(dirs):
        rest = dirs[:t] + dirs[t + 1:]
        yield p, rest
        yield p[:i] + (p[i] + 1,) + p[i + 1:], rest


def betti(points):
    """Ranks of the homology with two coefficients of the filled cells."""
    layers = cells(points)
    ranks = [0]
    for d in range(1, len(layers)):
        index = {c: i for i, c in enumerate(sorted(layers[d - 1]))}
        pivots, rank = {}, 0
        for c in layers[d]:
            v = 0
            for f in border(c):
                v ^= 1 << index[f]
            while v:
                top = v.bit_length()
                if top not in pivots:
                    pivots[top] = v
                    rank += 1
                    break
                v ^= pivots[top]
        ranks.append(rank)
    ranks.append(0)
    out = [len(layers[d]) - ranks[d] - ranks[d + 1] for d in range(len(layers))]
    while len(out) > 1 and not out[-1]:
        out.pop()
    return out


def collapse(points):
    """Collapse free faces as long as possible.  One point left means that the whole space shrinks to a point."""
    alive = set().union(*cells(points))
    above = {c: set() for c in alive}
    for c in alive:
        for f in border(c):
            above[f].add(c)
    todo = list(alive)
    while todo:
        f = todo.pop()
        if f in alive and len(above[f]) == 1:
            (c,) = above[f]
            if above[c]:
                continue
            alive -= {f, c}
            for cell in (f, c):
                for g in border(cell):
                    above[g].discard(cell)
                    todo.append(g)
    return alive


# ------------------------------------------------------------------------------------------------ solids

def box(x, y, z):
    """Unit cubes of a box.  Each range is given by its first and last cube."""
    return {(a, b, c) for a in range(x[0], x[1] + 1) for b in range(y[0], y[1] + 1) for c in range(z[0], z[1] + 1)}


def shift(body, v):
    return {(a + v[0], b + v[1], c + v[2]) for a, b, c in body}


def solids():
    """Housing and four moving blocks at the pose 1 on, 2 and 3 off, rider left.

    The rider is a bar of four cubes along x.  The sleeve of switch 2 holds it and slides along y.  Switches 1 and 3 are
    pins along z at the two ends of the bar.  A pin that is off fills the end place of the bar in the row y = 0."""
    rider = box((0, 3), (0, 0), (0, 0))
    sleeve = box((1, 3), (-1, 1), (-1, 1)) - box((1, 3), (0, 0), (0, 0)) | box((2, 2), (2, 6), (0, 0))

    def pin(x):
        out = -1 if x == 0 else 1
        return box((x, x), (0, 0), (-7, 0)) | box((min(x, x + out), max(x, x + out)), (0, 0), (-4, -4))

    first, last = pin(0), pin(4)
    hollow = (box((1, 3), (-1, 2), (-1, 1))             # the sleeve
              | box((0, 4), (0, 1), (0, 0))             # the bar
              | box((2, 2), (2, 4), (0, 0))             # the handle of switch 2
              | box((0, 0), (0, 0), (-6, 0)) | box((-1, 0), (0, 0), (-5, -4))
              | box((4, 4), (0, 0), (-6, 0)) | box((4, 5), (0, 0), (-5, -4)))
    housing = box((-2, 6), (-2, 4), (-6, 2)) - hollow
    return {"housing": housing, "1": shift(first, (0, 0, -1)), "2": sleeve, "3": last, "rider": rider}


def hand_solids(k, pitch=1):
    """Housing and k + 3 moving blocks for hands(k) at the pose with all pins in and the base and riders at 0.
    Switch j is a fork along z with prongs in both locks of its column.  The base is a plate with two windows along x.  Each
    rider hangs in a window, with a tooth below the plate and a head above it.  The pose overlaps, since all pins are in.
    With pitch 2 there are walls between the locks, for hands(k, comb=True)."""
    wide = pitch * (k - 1)
    plate = box((-1, wide + 1), (-1, 4), (1, 1)) - box((0, wide), (0, 0), (1, 1)) - box((0, wide), (3, 3), (1, 1))

    def rider(y):
        return box((0, 0), (y, y), (0, 2)) | box((0, 0), (y - 1, y + 1), (2, 2))

    hollow = (box((-1, wide + 1), (-1, 5), (1, 1)) | box((0, wide), (-1, 5), (2, 2))
              | box((0, wide), (1, 1), (0, 0)) | box((0, wide), (3, 3), (0, 0)))
    parts = {}
    for j in range(k):
        x = (pitch * j, pitch * j)
        parts["x", j] = box(x, (0, 0), (-3, 0)) | box(x, (4, 4), (-3, 0)) | box(x, (0, 4), (-3, -3)) | box(x, (2, 2), (-9, -3))
        hollow |= (box(x, (0, 0), (-4, 0)) | box(x, (4, 4), (-4, 0)) | box(x, (0, 4), (-4, -3)) | box(x, (2, 2), (-6, -3)))
    parts["h", 0], parts["h", 1], parts["h", 2] = plate, rider(0), rider(3)
    parts["housing"] = box((-3, wide + 3), (-3, 7), (-6, 4)) - hollow
    return parts


def hand_state(k, pose):
    """Shifts of the blocks of hand_solids at a pose of hands."""
    w, v, u = pose[k:]
    return tuple((0, 0, -x) for x in pose[:k]) + ((0, w, 0), (v, w, 0), (u, w, 0))


def rest_state(pose):
    """Shifts of the blocks of solids() at a pose of three()."""
    a, b, c, y = pose
    return (0, 0, 1 - a), (0, b, 0), (0, 0, -c), (y, b, 0)


def fitter(parts, names):
    """A test whether the named blocks fit into the housing and beside each other at given shifts."""
    cache = {}

    def fits(a, b, v):
        if (a, b, v) not in cache:
            cache[a, b, v] = not (parts[a] & shift(parts[b], v))
        return cache[a, b, v]

    def good(state):
        return all(fits("housing", n, v) for n, v in zip(names, state)) and all(
            fits(names[i], names[j], tuple(b - a for a, b in zip(state[i], state[j])))
            for i, j in combinations(range(len(names)), 2))

    return good


def flood(parts, names, start, limit=20000):
    """All arrangements that whole steps reach from start, when any group of blocks may move by one cube in any direction.
    Every other block and the housing stay where they are."""
    good = fitter(parts, names)
    if not good(start):
        raise ValueError("the start overlaps")
    seen, todo = {start}, [start]
    groups = [g for r in range(1, len(names) + 1) for g in combinations(range(len(names)), r)]
    while todo:
        state = todo.pop()
        for g, axis, d in product(groups, range(3), (-1, 1)):
            new = list(state)
            for i in g:
                v = list(state[i])
                v[axis] += d
                new[i] = tuple(v)
            new = tuple(new)
            if new not in seen and good(new):
                seen.add(new)
                todo.append(new)
                if len(seen) > limit:
                    raise RuntimeError("the blocks escape")
    return seen


def overlap(parts, names, state):
    """Number of cubes that two blocks, or a block and the housing, share."""
    bodies = [shift(parts[n], v) for n, v in zip(names, state)] + [parts["housing"]]
    return sum(len(a & b) for a, b in combinations(bodies, 2))


def joined(body):
    """Is a set of cubes one piece?"""
    todo, seen = [min(body)], {min(body)}
    while todo:
        p = todo.pop()
        for axis, d in product(range(3), (-1, 1)):
            q = p[:axis] + (p[axis] + d,) + p[axis + 1:]
            if q in body and q not in seen:
                seen.add(q)
                todo.append(q)
    return len(seen) == len(body)


def drops(groups):
    """Can the groups of cubes be put in place one after the other, each straight down from any height?"""
    below = set()
    for body in groups:
        if any(shift(body, (0, 0, t)) & below for t in range(40)):
            return False
        below |= body
    return True


def layers(parts, names, cuts, state):
    """The housing cut by level planes, with the blocks at a state.  Returns the layers from the bottom and the blocks."""
    z = [-99] + list(cuts) + [99]
    walls = [{c for c in parts["housing"] if lo <= c[2] < hi} for lo, hi in zip(z, z[1:])]
    return walls, {n: shift(parts[n], v) for n, v in zip(names, state)}


def assembled(k=None, pitch=1):
    """Put the blocks of solids(), or of hand_solids(k), together from above.  In solids() the rider is first slid into the
    sleeve along x."""
    if k is None:
        names = ["1", "2", "3", "rider"]
        walls, at = layers(solids(), names, (-3, 1), rest_state((1, 0, 0, 0)))
        slide = not any(shift(at["rider"], (-t, 0, 0)) & at["2"] for t in range(40))
        order = [walls[0], at["1"], at["3"], walls[1], at["2"] | at["rider"], walls[2]]
        return slide and all(map(joined, walls)) and drops(order)
    names = [("x", j) for j in range(k)] + [("h", h) for h in range(3)]
    walls, at = layers(hand_solids(k, pitch), names, (-2, 2), hand_state(k, (1,) + (0,) * (k + 2)))
    return all(map(joined, walls)) and drops(
        [walls[0]] + [at["x", j] for j in range(k)] + [walls[1]] + [at["h", h] for h in range(3)] + [walls[2]])


def test_solids(machine, parts, names, place):
    """Compare the blocks with the rule.  Returns the number of legal poses, the least overlap of a pose that is not legal
    and whether the flood of the blocks reaches exactly the legal poses."""
    everything = list(product(*[(0, 1)] * machine.k, *map(range, machine.places)))
    legal = {p for p in everything if machine.legal(p)}
    good = fitter(parts, names)
    assert all(good(place(p)) == (p in legal) for p in everything)
    reached = flood(parts, names, place(min(legal)))
    return len(legal), min(overlap(parts, names, place(p)) for p in everything if p not in legal), reached == {
        place(p) for p in legal}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--least", action="store_true", help="complete searches with one hidden piece")
    parser.add_argument("--families", action="store_true", help="test the explicit machines")
    parser.add_argument("--solids", action="store_true", help="test the blocks")
    args = parser.parse_args()
    everything = not (args.least or args.families or args.solids)
    if args.least or everything:
        for along in (False, True):
            for k, top in ((3, 4), (4, 4)):
                for n in range(1, top + 1):
                    found = one_rider(k, n, along)
                    print("along " if along else "across", f"k={k} places={n}", "yes" if found else "no")
    if args.families or everything:
        for name, m in [("three", three())] + [(f"teams {k}", teams(k)) for k in range(4, 8)] + [
                (f"hands {k}", hands(k)) for k in range(3, 6)] + [("plate", plate())]:
            print(f"{name:8} pieces {len(m.places)} places {m.places} poses {len(m.poses())}",
                  "exact" if not faults(m, some) else "WRONG",
                  f"ranks {betti(m.poses())}" if m.k <= 5 else "")
    if args.solids or everything:
        for k, pitch in ((3, 0), (3, 1), (4, 1), (3, 2), (4, 2)):
            if pitch:
                name = f"hands {k}" + " with walls" * (pitch == 2)
                machine, parts = hands(k, pitch == 2), hand_solids(k, pitch)
                names = [("x", j) for j in range(k)] + [("h", h) for h in range(3)]
                place = lambda p, k=k: hand_state(k, p)
            else:
                name, machine, parts, names, place = "three", three(), solids(), ["1", "2", "3", "rider"], rest_state
            count, least, same = test_solids(machine, parts, names, place)
            print(f"{name:18} blocks {len(names)} one piece each {all(map(joined, parts.values()))} legal poses {count}",
                  f"same poses {same} least overlap {least} drops together {assembled(k, pitch) if pitch else assembled()}",
                  f"ranks {betti(machine.poses())}")


if __name__ == "__main__":
    main()
