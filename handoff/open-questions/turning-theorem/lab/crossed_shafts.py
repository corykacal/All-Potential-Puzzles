"""Turning shafts that play a given puzzle: layout, solid contacts, full search.

The puzzle is a list of rules about switches. A rule is a list of one to three wishes.
A wish is a pair (switch, allowed positions), or a signed number for a switch with two
positions: 3 means "switch 3 is on", -3 means "switch 3 is off".

Lower shafts run along x, one for each switch. Upper shafts run along y above them, one
for each rule. Every shaft only turns. Lengths are in millimeters, angles in degrees.
See research/universal/crossed_shafts.md for the proof.

    python -B lab/crossed_shafts.py --puzzle cam_bank            solve it in the box
    python -B lab/crossed_shafts.py --puzzle not_all --parts     list of shafts and fans
    python -B lab/crossed_shafts.py --margins                    what the sizes tolerate
"""
import argparse
import json
from collections import deque
from dataclasses import dataclass
from itertools import product
from math import asin, atan2, cos, degrees, hypot, inf, radians, sin

PUZZLES = {
    # name: (positions of every switch, rules)
    "not_all": ([2, 2, 2], [[-1, -2, -3]]),
    "six_ring": ([2, 2, 2], [[1, 2, 3], [-1, -2, -3]]),
    "one_ring": ([4], []),
    "gate": ([4, 2], [[(0, {2}), -2]]),
    "two_dials": ([3, 4, 2], [[(0, {0}), (1, {0, 1}), 3], [(0, {1, 2}), (1, {2, 3})], [-3, (1, {3})]]),
    "cam_bank": ([2] * 4, [[1, 2, -3], [1, -2, 3], [-1, 2, 4], [-2, 3, -4]]),
}


@dataclass(frozen=True)
class Sizes:
    """A fan is a sector of a disc. `reach` is its radius, `thick` its thickness."""
    height: float = 20     # between the two layers of axes
    reach: float = 12      # radius of a fan
    thick: float = 2       # thickness of a fan
    axle: float = 3        # radius of a shaft
    pitch: float = 28      # between neighboring axes of one layer
    rule_half: float = 85  # a fan covers this much on each side of a wish
    lean: float = 40       # a switch fan covers half the way to the next position plus this

    def switch_half(self, places):
        return 180 / places + min(self.lean, 90 / places * 0.9)

    def grow(self, play=0.0):
        """A fan this far from the crossing line can no longer touch the other shaft's fan."""
        return degrees(atan2(self.thick / 2 + 2 * play, self.height - self.reach - 2 * play))

    def shrink(self, play=0.0):
        """Two fans that cover the line with this much to spare touch in spite of the play."""
        return degrees(asin(2 * play / self.height))


class Box:
    def __init__(self, places, rules, sizes=Sizes()):
        self.places, self.sizes = list(places), sizes
        self.rules, self.always = [], []
        for rule in rules:
            wishes = {}
            for wish in rule:
                if isinstance(wish, int):
                    if wish == 0 or self.places[abs(wish) - 1] != 2:
                        raise ValueError("A signed number needs a switch with two positions.")
                    wish = abs(wish) - 1, {int(wish > 0)}
                i, allowed = wish
                wishes[i] = wishes.get(i, set()) | {v % self.places[i] for v in allowed}
            if not 1 <= len(wishes) <= 3:
                raise ValueError("A rule names one to three switches.")
            wishes = [(i, frozenset(a)) for i, a in wishes.items()]
            if any(len(a) == self.places[i] for i, a in wishes):
                self.always.append(wishes)   # always true, so it needs no shaft
            else:
                self.rules.append([wishes[k % len(wishes)] for k in range(3)])

    # the puzzle itself
    def legal(self, x):
        return all(any(x[i] in a for i, a in rule) for rule in self.rules)

    def neighbors(self, x):
        for i, q in enumerate(self.places):
            for v in {(x[i] + 1) % q, (x[i] - 1) % q}:
                y = x[:i] + (v,) + x[i + 1:]
                if self.legal(y):
                    yield y

    def settings(self):
        return [x for x in product(*map(range, self.places)) if self.legal(x)]

    def distances(self, start):
        seen, queue = {start: 0}, deque([start])
        while queue:
            x = queue.popleft()
            for y in self.neighbors(x):
                if y not in seen:
                    seen[y] = seen[x] + 1
                    queue.append(y)
        return seen

    # fans, as arcs of turning angles at which they stand on the crossing line
    def crossings(self):
        """(switch, rule, angles of the switch shaft, angles of the rule shaft).

        Angles are (center, half width). The switch shaft stands at 360 v / places for
        position v, the rule shaft at 120 k for wish k."""
        for r, rule in enumerate(self.rules):
            for i in sorted({i for i, _ in rule}):
                q, allowed = self.places[i], dict(rule)[i]
                half = self.sizes.switch_half(q)
                yield (i, r, [(360 * v / q, half) for v in range(q) if v not in allowed],
                       [(120 * k, self.sizes.rule_half) for k in range(3) if rule[k][0] == i])


def gap(angle, arcs):
    """How far the shaft is from an angle at which the fan covers the crossing line."""
    return min((max(0.0, abs((angle - c + 180) % 360 - 180) - half) for c, half in arcs),
               default=180.0)


def top(away, sizes):
    """How high a fan and its shaft rise above the axis inside the crossing column.

    The column is the square of side `thick` in which the two slabs meet."""
    if away <= 0:
        return sizes.reach
    if away >= 90:
        return sizes.axle
    t = radians(away)
    return max(sizes.axle, cos(t) * min(sizes.reach, sizes.thick / 2 / sin(t)))


def touch(low, high, sizes):
    """Do the solids of one crossing meet? Exact for sectors of the given thickness."""
    return top(low, sizes) + top(high, sizes) >= sizes.height


# ---------------------------------------------------------------- search of the whole box

def cells(places):
    """The circle of one shaft: position v alone, then the border between v and v + 1."""
    return [(v,) for v in range(places)] + [(v, (v + 1) % places) for v in range(places)]


def rule_cells():
    return cells(3)


def search(box, start):
    """Fewest changes of the record for every pose class of the whole box.

    Every circle is cut where a fan begins or stops to cover the line. On a cell the contacts
    do not change. A cell is written as the positions that it shows, one or two. The record is
    what an observer writes down. It must be a position that the shaft shows. Two shafts that
    pass a cut at the same moment are both on a border then, so one can go first."""
    n = len(box.places)
    kinds = [cells(q) for q in box.places] + [rule_cells()] * len(box.rules)
    near = []
    for kind in kinds:
        near.append({c: [d for d in kind if d != c and len(c) != len(d)
                         and (set(c) <= set(d) or set(d) <= set(c))] for c in kind})

    def fits(pose):
        return all(v in rule[k][1]
                   for r, rule in enumerate(box.rules) for k in pose[n + r]
                   for v in pose[rule[k][0]])

    first = next(tuple((v,) for v in start) + ks
                 for ks in product([(0,), (1,), (2,)], repeat=len(box.rules))
                 if fits(tuple((v,) for v in start) + ks))
    dist = {(first, start): 0}
    queue = deque([(first, start)])
    best = {}
    while queue:
        node = queue.popleft()
        pose, record = node
        d = dist[node]
        best[record] = min(d, best.get(record, inf))
        for i in range(n):
            if len(pose[i]) == 2:
                for v in pose[i]:
                    if v != record[i]:
                        new = pose, record[:i] + (v,) + record[i + 1:]
                        if d + 1 < dist.get(new, inf):
                            dist[new] = d + 1
                            queue.append(new)
        for j, c in enumerate(pose):
            for e in near[j][c]:
                if j < n and record[j] not in e:
                    continue
                other = pose[:j] + (e,) + pose[j + 1:]
                new = other, record
                if d < dist.get(new, inf) and fits(other):
                    dist[new] = d
                    queue.appendleft(new)
    return best, len({p for p, _ in dist})


# ---------------------------------------------------------------- the parts

def merged(arcs):
    """Join overlapping arcs (center, half) into arcs (from, to)."""
    spans = sorted((c - h, c + h) for c, h in arcs)
    out = []
    for a, b in spans:
        if out and a <= out[-1][1]:
            out[-1][1] = max(b, out[-1][1])
        else:
            out.append([a, b])
    if len(out) > 1 and out[-1][1] - 360 >= out[0][0]:
        last = out.pop()
        out[0][0] = last[0] - 360
    return [[0, 360]] if any(b - a >= 360 for a, b in out) else [[round(a, 3), round(b, 3)] for a, b in out]


def parts(box):
    """Every shaft with its fans. A fan angle is measured on the shaft itself.

    For a lower shaft the angle runs from up (+z) toward +y. For an upper shaft it runs from
    down (-z) toward +x. When the shaft is turned by t, what is at angle a moves to a + t. So
    a fan covers the crossing line when -t is one of its angles."""
    s = box.sizes
    n, m = len(box.places), max(1, len(box.rules))
    margin = s.reach + s.thick + 2
    span_x, span_y = (m - 1) * s.pitch, (n - 1) * s.pitch
    low = [dict(name=f"switch {i + 1}", along="x", line=dict(y=i * s.pitch, z=0),
                radius=s.axle, start=-margin - 6, end=span_x + margin + 6,
                stops={str(v): round(360 * v / q, 3) for v, q in
                       ((v, box.places[i]) for v in range(box.places[i]))}, fans=[])
           for i, q in enumerate(box.places)]
    high = [dict(name=f"rule {r + 1}", along="y", line=dict(x=r * s.pitch, z=s.height),
                 radius=s.axle, start=-margin - 6, end=span_y + margin + 6,
                 stops={f"switch {i + 1} in {sorted(a)}": [120 * k for k in range(3) if rule[k] == (i, a)]
                        for i, a in rule}, fans=[]) for r, rule in enumerate(box.rules)]
    for i, r, switch_arcs, rule_arcs in box.crossings():
        for shaft, at, arcs, other in ((low[i], r * s.pitch, switch_arcs, high[r]["name"]),
                                       (high[r], i * s.pitch, rule_arcs, low[i]["name"])):
            shaft["fans"].append(dict(center=at, thickness=s.thick, radius=s.reach, meets=other,
                                      degrees=merged([(-c, h) for c, h in arcs])))
    walls = dict(x=[-margin - 4, -margin, span_x + margin, span_x + margin + 4],
                 y=[-margin - 4, -margin, span_y + margin, span_y + margin + 4],
                 z=[-s.reach - 2, s.height + s.reach + 2],
                 note="Walls are 4 thick. Shafts turn in slots that are open at the top and get "
                      "a filler from above. Collars on both sides of a wall hold a shaft lengthwise.")
    return dict(units="mm and degrees", lower=low, upper=high, walls=walls,
                rules_without_a_shaft=len(box.always), clearances=clearances(s),
                angle_reserve=reserve(box))


def clearances(s):
    """Free distance between parts that must never touch, for every pair of poses."""
    return {"fan edge to the other layer's shafts": s.height - s.reach - s.axle,
            "fan edge to the next fan of the same layer": s.pitch - 2 * s.reach,
            "fan edge to a fan of another crossing": s.pitch - s.reach - s.thick / 2,
            "shafts of the two layers": s.height - 2 * s.axle,
            "overlap of two fans on the line": 2 * s.reach - s.height}


def reserve(box, play=0.0):
    """Degrees by which every fan edge may be off before the proof stops, with every point of
    every part up to `play` mm away from its place. Negative means that the sizes do not work."""
    s = box.sizes
    if (2 * play > min(s.thick, 2 * s.reach - s.height)
            or 2 * play >= min(s.height - s.reach - s.axle, s.pitch - 2 * s.reach)):
        return -inf
    grow, shrink = s.grow(play), s.shrink(play)
    room = [s.rule_half - shrink - 60, 120 - s.rule_half - grow]
    for q in box.places:
        half = s.switch_half(q)
        room += [half - shrink - 180 / q, 360 / q - half - grow]
    return round(min(room), 3)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--puzzle", choices=PUZZLES, default="cam_bank")
    parser.add_argument("--parts", action="store_true", help="print the shafts and fans as JSON")
    parser.add_argument("--margins", action="store_true")
    args = parser.parse_args()
    box = Box(*PUZZLES[args.puzzle])
    if args.parts:
        print(json.dumps(parts(box), indent=1))
    elif args.margins:
        for name, value in clearances(box.sizes).items():
            print(f"{value:5.1f} mm  {name}")
        for play in (0, 0.1, 0.25, 0.5):
            print(f"play {play} mm: every fan edge may be off by {reserve(box, play)} degrees")
    else:
        start = box.settings()[0]
        best, poses = search(box, start)
        plain = box.distances(start)
        print(f"{len(box.places)} switch shafts, {len(box.rules)} rule shafts, {poses} classes of poses")
        for x, d in sorted(best.items(), key=lambda item: (item[1], item[0])):
            print(*x, " changes", d, " rules alone", plain.get(x))


if __name__ == "__main__":
    main()
