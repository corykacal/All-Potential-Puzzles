"""Which in-between stops do dials need?

Dials turn on fixed axles and block each other in pairs. A rule says that dial i may not be in one arc
while dial j is in another arc. From these arcs the program works out

* the cells of every dial (the ends of its arcs and the open arcs between them),
* what every cell blocks, and the valleys: the places where a dial blocks less than on both sides,
* the list of stops: one in every valley, a click if there is one,
* whether whole clicks are enough, and if not, a motion that clicks cannot follow.

The statements behind it are in research/universal/dial_stops.md and proofs/DialStops.lean.

    python -B lab/dial_stops.py                 all built-in examples
    python -B lab/dial_stops.py three_dials     one of them
    python -B lab/dial_stops.py machine.json    a machine of your own

A file holds angles as fractions of a full turn, as text or numbers:

    {"touching": "blocked",
     "dials":   {"I": {"clicks": ["0", "1/2"]}, "A": {"clicks": ["0", "1/2"]}},
     "sliders": {"S": {"clicks": [0, 1, 2], "from": 0, "to": 2}},
     "rules":   [["I", "-1/5", "1/5", "A", "1/10", "9/10"]]}

The rule in this example blocks I between -1/5 and 1/5 of a turn together with A between 1/10 and 9/10.
An arc runs forward from the first to the second number. A slider has places in place of angles.
"""
import itertools
import json
import sys
from collections import deque
from fractions import Fraction as Fr


class Part:
    """One dial (a circle of length 1) or one slider (from `lo` to `hi`) cut into cells."""

    def __init__(self, name, clicks, marks, lo=None, hi=None):
        self.name, self.circle = name, lo is None
        self.clicks = [Fr(c) % 1 if self.circle else Fr(c) for c in clicks]
        if self.circle:
            ends = sorted({Fr(m) % 1 for m in marks}) or [Fr(0)]
        else:
            self.lo, self.hi = Fr(lo), Fr(hi)
            ends = sorted({Fr(m) for m in marks if self.lo < Fr(m) < self.hi} | {self.lo, self.hi})
        # a cell is (start, end); start == end for a single mark
        self.cells = []
        if self.circle:
            for a, b in zip(ends, ends[1:] + [ends[0] + 1]):
                self.cells += [(a, a), (a, b)]
        else:
            for a, b in zip(ends, ends[1:]):
                self.cells += [(a, a), (a, b)]
            self.cells.append((ends[-1], ends[-1]))
        self.n = len(self.cells)
        self.click_cells = {}
        for c in self.clicks:
            self.click_cells.setdefault(self.cell(c), []).append(c)

    def point(self, k):
        a, b = self.cells[k]
        m = (a + b) / 2
        return m % 1 if self.circle else m

    def cell(self, x):
        for k, (a, b) in enumerate(self.cells):
            if a == b:
                if x == a:
                    return k
            elif 0 < ((x - a) % 1 if self.circle else x - a) < b - a:
                return k
        raise ValueError(f"{self.name} has no place {x}")

    def beside(self, k):
        """The neighboring cells, before and after. None at a wall."""
        if self.circle:
            return (k - 1) % self.n, (k + 1) % self.n
        return (k - 1 if k else None, k + 1 if k + 1 < self.n else None)

    def show(self, k):
        a, b = self.cells[k]
        return f"{a}" if a == b else f"({a}, {b})"


class Machine:
    def __init__(self, dials, rules, sliders=None, touching="blocked"):
        assert touching in ("blocked", "allowed")
        self.touching = touching
        sliders = sliders or {}
        marks = {n: [] for n in list(dials) + list(sliders)}
        self.rules = [(i, Fr(a), Fr(b), j, Fr(c), Fr(d)) for i, a, b, j, c, d in rules]
        for i, a, b, j, c, d in self.rules:
            assert i != j and a <= b and c <= d
            marks[i] += [a, b]
            marks[j] += [c, d]
        self.parts = [Part(n, s["clicks"], marks[n]) for n, s in dials.items()]
        self.parts += [Part(n, s["clicks"], marks[n], s["from"], s["to"]) for n, s in sliders.items()]
        self.index = {p.name: k for k, p in enumerate(self.parts)}
        self.block = {}
        size = len(self.parts)
        for i, j in itertools.combinations(range(size), 2):
            pairs = set()
            for r in self.rules:
                for a, b in ((i, j), (j, i)):
                    if (r[0], r[3]) == (self.parts[a].name, self.parts[b].name):
                        A = [k for k in range(self.parts[a].n) if self.inside(a, k, r[1], r[2])]
                        B = [k for k in range(self.parts[b].n) if self.inside(b, k, r[4], r[5])]
                        pairs |= {(x, y) if a == i else (y, x) for x in A for y in B}
            self.block[i, j] = pairs
            self.block[j, i] = {(y, x) for x, y in pairs}
        self.rows = [[frozenset((j, y) for j in range(size) if j != i
                                for x, y in self.block[i, j] if x == k)
                      for k in range(p.n)] for i, p in enumerate(self.parts)]

    def inside(self, i, k, a, b):
        p = self.parts[i]
        x = p.point(k)
        if p.circle:
            if b - a >= 1:
                return self.touching == "blocked" or b - a > 1 or x != a % 1
            x = (x - a) % 1
            b, a = b - a, Fr(0)
        return a < x < b if self.touching == "allowed" else a <= x <= b

    # ---------------------------------------------------------------- one dial

    def valleys(self, i):
        """Longest runs of cells with equal rows whose neighbors block more. A wall blocks everything."""
        p, row = self.parts[i], self.rows[i]
        if len(set(row)) == 1:
            return [list(range(p.n))]
        start = 0
        if p.circle:
            while row[start] == row[start - 1]:
                start += 1
        order = [(start + k) % p.n for k in range(p.n)]
        runs = [list(g) for _, g in itertools.groupby(order, key=lambda k: row[k])]
        found = []
        for t, run in enumerate(runs):
            before = runs[t - 1] if t or p.circle else None
            after = runs[(t + 1) % len(runs)] if t + 1 < len(runs) or p.circle else None
            if all(o is None or row[o[0]] > row[run[0]] for o in (before, after)):
                found.append(run)
        return found

    def rounding(self, i, a):
        """A click reached from cell a through cells that block no more than a, or None."""
        p, row = self.parts[i], self.rows[i]
        for side in (0, 1):
            k, seen = a, 0
            while k is not None and seen <= p.n and row[k] <= row[a]:
                if k in p.click_cells:
                    return k
                k, seen = p.beside(k)[side], seen + 1
        return None

    def passes(self, i):
        return all(set(v) & set(self.parts[i].click_cells) for v in self.valleys(i))

    def stops(self, i):
        """One stop for every valley, and whether it is a click."""
        p, out = self.parts[i], []
        for v in self.valleys(i):
            clicks = [c for k in v for c in p.click_cells.get(k, [])]
            arcs = [k for k in v if p.cells[k][0] != p.cells[k][1]]
            best = max(arcs, key=lambda k: p.cells[k][1] - p.cells[k][0]) if arcs else v[0]
            out.append((clicks[0], True) if clicks else (p.point(best), False))
        return out

    def with_stops(self):
        """The same machine with the missing stops added to the clicks."""
        new = object.__new__(Machine)
        new.__dict__.update(self.__dict__)
        new.parts = []
        for i, p in enumerate(self.parts):
            q = object.__new__(Part)
            q.__dict__.update(p.__dict__)
            q.clicks = p.clicks + [s for s, click in self.stops(i) if not click]
            q.click_cells = {}
            for c in q.clicks:
                q.click_cells.setdefault(q.cell(c), []).append(c)
            new.parts.append(q)
        return new

    # ---------------------------------------------------------------- the whole machine

    def legal(self, c):
        return all((c[i], c[j]) not in self.block[i, j]
                   for i, j in itertools.combinations(range(len(c)), 2))

    def free(self, c, i, k):
        """Is cell k of dial i free while the others stand as in c?"""
        return all((k, c[j]) not in self.block[i, j] for j in range(len(c)) if j != i)

    def cell_moves(self, c):
        for i, p in enumerate(self.parts):
            for k in set(p.beside(c[i])) - {None}:
                if self.free(c, i, k):
                    yield i, c[:i] + (k,) + c[i + 1:]

    def click_moves(self, c):
        for i, p in enumerate(self.parts):
            for side in (0, 1):
                k = p.beside(c[i])[side]
                while k is not None and self.free(c, i, k) and k != c[i]:
                    if k in p.click_cells:
                        yield i, c[:i] + (k,) + c[i + 1:]
                        break
                    k = p.beside(k)[side]

    def at_clicks(self):
        return [c for c in itertools.product(*(sorted(p.click_cells) for p in self.parts)) if self.legal(c)]

    def arrangements(self):
        return [c for c in itertools.product(*(range(p.n) for p in self.parts)) if self.legal(c)]

    def components(self, nodes, moves):
        mark, number = {}, 0
        for s in nodes:
            if s in mark:
                continue
            mark[s], todo = number, [s]
            while todo:
                for _, d in moves(todo.pop()):
                    if d not in mark:
                        mark[d] = number
                        todo.append(d)
            number += 1
        return mark

    def route(self, start, goals, moves):
        back, todo = {start: None}, deque([start])
        while todo:
            c = todo.popleft()
            if c in goals:
                out = []
                while back[c]:
                    i, d = back[c]
                    out.append((i, d, c))
                    c = d
                return out[::-1]
            for i, d in moves(c):
                if d not in back:
                    back[d] = (i, c)
                    todo.append(d)
        return None

    def verdict(self):
        """('kit', None): every valley has a click, so clicks are enough in every machine of these dials.
        ('machine', None): a valley has no click, but in this machine clicks join the same arrangements.
        ('no', motion): a continuous motion between two arrangements at clicks that clicks cannot follow."""
        if all(self.passes(i) for i in range(len(self.parts))):
            return "kit", None
        whole = self.at_clicks()
        by_click = self.components(whole, self.click_moves)
        by_cell = self.components(whole, self.cell_moves)
        best = None
        for s in whole:
            goals = {t for t in whole if by_cell[s] == by_cell[t] and by_click[s] != by_click[t]}
            if goals:
                r = self.route(s, goals, self.cell_moves)
                if best is None or len(r) < len(best):
                    best = r
        return ("no", self.turns(best)) if best else ("machine", None)

    def turns(self, route):
        """Cell steps joined into turns (part, from, to) between places where another part moves next."""
        out = []
        for i, c, d in route:
            if out and out[-1][0] == i:
                out[-1] = (i, out[-1][1], d[i])
            else:
                out.append((i, c[i], d[i]))
        return [(self.parts[i].name, self.place(i, a), self.place(i, b)) for i, a, b in out]

    def place(self, i, k):
        p = self.parts[i]
        return p.click_cells[k][0] if k in p.click_cells else p.point(k)

    # ---------------------------------------------------------------- shape, for touching allowed

    def euler(self):
        """Euler number of the legal space, counted by cells."""
        assert self.touching == "allowed"
        return sum((-1) ** sum(p.cells[k][0] != p.cells[k][1] for p, k in zip(self.parts, c))
                   for c in self.arrangements())

    def click_euler(self):
        """Euler number of the cube complex of the clicks."""
        lists = []
        for p in self.parts:
            ks = sorted(p.click_cells)
            cells = [((k,), 0) for k in ks]
            gaps = list(zip(ks, ks[1:] + ks[:1])) if p.circle else list(zip(ks, ks[1:]))
            for a, b in gaps:
                way = range(a, b + 1) if a < b else list(range(a, p.n)) + list(range(b + 1))
                # a click that lies inside an arc shares this arc with the way, a click at a mark does not
                way = [k for k in way if k not in (a, b) or p.cells[k][0] != p.cells[k][1]]
                cells.append((tuple(way), 1))
            lists.append(cells)
        total = 0
        for c in itertools.product(*lists):
            if all((x, y) not in self.block[i, j] for i, j in itertools.combinations(range(len(c)), 2)
                   for x in c[i][0] for y in c[j][0]):
                total += (-1) ** sum(d for _, d in c)
        return total

    def report(self):
        out = []
        for i, p in enumerate(self.parts):
            out.append(f"{'dial' if p.circle else 'slider'} {p.name}: {p.n} cells, "
                       f"clicks at {', '.join(map(str, p.clicks))}")
            for run in self.valleys(i):
                out.append("  valley " + " ".join(p.show(k) for k in run)
                           + ("" if set(run) & set(p.click_cells) else "   <- no click"))
            out.append("  stops: " + ", ".join(f"{s}{'' if c else ' (add)'}" for s, c in self.stops(i)))
        kind, motion = self.verdict()
        if kind == "kit":
            out.append("whole clicks are enough, in every machine made of these dials")
        elif kind == "machine":
            out.append("a valley has no click, but in this machine whole clicks join the same arrangements")
        else:
            out.append("whole clicks are NOT enough. A motion that they cannot follow:")
            out += [f"  turn {n} from {a} to {b}" for n, a, b in motion]
        return "\n".join(out)


# -------------------------------------------------------------------- examples

def three_dials():
    """Any two are captured by whole clicks, all three are not."""
    return chain(3)


def chain(n):
    """n dials of which any n - 1 are captured by whole clicks and all n are not."""
    assert n >= 3
    half = {"clicks": ["0", "1/2"]}
    names = ["D%d" % k for k in range(n - 1)]
    near0, near1 = ("-1/10", "1/10"), ("2/5", "3/5")

    def outside(arc):
        a, b = map(Fr, arc)
        return b, a + 1

    rules = [("I", "-1/5", "1/5", names[0], *outside(near0)),
             ("I", "3/10", "7/10", names[-1], *outside(near0))]
    if n == 3:
        rules.append((names[0], *outside(near1), names[1], *outside(near1)))
    else:
        # D0 at 0 asks for D1 at 1, D1 at 1 asks for D2 at 1, and so on
        rules.append((names[0], *outside(near1), names[1], *outside(near1)))
        for a, b in zip(names[1:], names[2:]):
            rules.append((a, *outside(near0), b, *outside(near1)))
    return Machine({"I": half, **{d: half for d in names}}, rules)


def crossbars(radius, n=3):
    """Two sliders that block each other near the pairs (0, 1) and (1, 1) of whole places."""
    r = Fr(radius)
    return Machine({}, [("x", q - r, q + r, "y", 1 - r, 1 + r) for q in (0, 1)],
                   {"x": {"clicks": [0, 1], "from": 0, "to": 1},
                    "y": {"clicks": [0, 1, 2], "from": 0, "to": 2}}, "allowed")


def without(m, name):
    """The machine without one of its parts."""
    dials = {p.name: {"clicks": p.clicks} for p in m.parts if p.circle and p.name != name}
    sliders = {p.name: {"clicks": p.clicks, "from": p.lo, "to": p.hi}
               for p in m.parts if not p.circle and p.name != name}
    return Machine(dials, [r for r in m.rules if name not in (r[0], r[3])], sliders, m.touching)


def mesh_turns(n, width, length):
    """Fewest single turns that take n parts from 0 to `length` while no two places differ by more than
    `width`. Whole places only, so choose width divisible by n - 1."""
    start, goal = (0,) * n, (length,) * n
    dist, todo = {start: 0}, deque([start])
    while todo:
        c = todo.popleft()
        if c == goal:
            return dist[c]
        for i in range(n):
            rest = c[:i] + c[i + 1:]
            for x in range(max(rest) - width, min(rest) + width + 1):
                d = tuple(sorted(rest + (x,)))      # the parts are alike
                if 0 <= x <= length and d not in dist:
                    dist[d] = dist[c] + 1
                    todo.append(d)


EXAMPLES = {"three_dials": three_dials, "chain_of_five": lambda: chain(5),
            "loose_crossbars": lambda: crossbars("2/5"), "tight_crossbars": lambda: crossbars("3/5")}


def load(path):
    with open(path) as f:
        d = json.load(f)
    return Machine(d.get("dials", {}), [tuple(r) for r in d["rules"]], d.get("sliders"),
                   d.get("touching", "blocked"))


if __name__ == "__main__":
    names = sys.argv[1:] or list(EXAMPLES)
    for name in names:
        print(f"== {name}")
        print((EXAMPLES[name]() if name in EXAMPLES else load(name)).report())
        print()
