# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""Classic puzzles as boxes of sliding plates with one hidden rod per rule.

A plate has two places, 0 and 1. A rule is a short list of literals such as "-a b c" (a is at 0, or b
or c is at 1) with at most three plates, and it becomes one rod. A setting of all plates is legal when
it meets every rule. A player slides one plate at a time through legal settings. `read` turns a legal
setting into a position of the original puzzle. A slide that changes the reading is a visible move.
proofs/PlatesOnRods.lean (`machine_box`) turns such a list of rules into solid parts.

  python -B lab/classic_rod_boxes.py            the table
  python -B lab/classic_rod_boxes.py wolf       one box with its rules

Names that end in s are the same puzzles in the smallest code with one setting for each position
(`smallest`). Those codes need fewer parts, but a plate no longer stands for a part of the puzzle.

Notes: research/puzzles/classic_rod_boxes.md. Tests: lab/test_classic_rod_boxes.py.
"""
from collections import deque
from itertools import combinations, permutations, product
import sys


# ---- graphs -----------------------------------------------------------------------------------

def grow(start, steps):
    """The puzzle graph {position: set of positions one move away} reached from the given starts."""
    graph, todo = {}, list(start)
    while todo:
        p = todo.pop()
        if p not in graph:
            graph[p] = set(steps(p))
            todo.extend(graph[p])
    return graph


def distance(graph, start, goal):
    """Fewest moves from start to a position that meets goal, or None."""
    far, line = {start: 0}, deque([start])
    while line:
        p = line.popleft()
        if goal(p):
            return far[p]
        for q in graph[p]:
            if q not in far:
                far[q] = far[p] + 1
                line.append(q)
    return None


# ---- boxes ------------------------------------------------------------------------------------

class Box:
    def __init__(self, name, plates, rules, read, graph, start, goal, helpers=()):
        self.name, self.plates, self.read = name, plates.split(), read
        self.rules = [r.split() for r in rules]
        self.graph, self.start, self.goal = graph, start, goal
        self.helpers = list(helpers)
        at = {p: i for i, p in enumerate(self.plates)}
        self.coded = [[(at[l.lstrip("-")], 0 if l[0] == "-" else 1) for l in r] for r in self.rules]

    def legal(self):
        """Every legal setting as a whole number, plate i being bit i."""
        n = len(self.plates)
        due = [[] for _ in range(n)]
        for r in self.coded:
            due[max(i for i, _ in r)].append(r)
        level = [0]
        for i in range(n):
            level = [s for t in level for s in (t, t | 1 << i)
                     if all(any(s >> j & 1 == v for j, v in r) for r in due[i])]
        return level

    def check(self):
        """Full search. The box plays exactly like the puzzle when this returns without an error.

        Every legal setting reads as a position and every position is shown. All settings of one
        position are joined by slides that leave the reading alone. A slide that changes the reading
        is a move of the puzzle, and every move of the puzzle is such a slide. Hence plays with k
        visible slides join two settings exactly when solutions with k moves join their readings.
        """
        assert all(1 <= len(r) <= 3 for r in self.rules), "a rule is too long"
        names = self.plates
        shown, moves, parent = {}, set(), {}
        settings = self.legal()
        for s in settings:
            shown[s] = self.read({p: s >> i & 1 for i, p in enumerate(names)})
            assert shown[s] in self.graph, ("no such position", shown[s])
            parent[s] = s

        def root(s):
            while parent[s] != s:
                parent[s] = parent[parent[s]]
                s = parent[s]
            return s

        for s in settings:
            for i in range(len(names)):
                t = s | 1 << i
                if t != s and t in shown:
                    p, q = shown[s], shown[t]
                    if p == q:
                        parent[root(s)] = root(t)
                    else:
                        moves |= {(p, q), (q, p)}
        classes = {(shown[s], root(s)) for s in settings}
        assert {p for p, _ in classes} == set(self.graph), "a position is missing"
        assert len(classes) == len(self.graph), "a position falls apart"
        assert moves == {(p, q) for p in self.graph for q in self.graph[p]}, "other moves"
        return len(settings)

    def outside(self):
        """The outside of the proved box in cubes: 8M+N+3 by 3N+2M+3 by N+7."""
        n, m = len(self.plates), len(self.rules)
        return 8 * m + n + 3, 3 * n + 2 * m + 3, n + 7

    def length_mm(self, gap=0.2):
        """Longest side when N+M+1 gaps together just stay below one cube, as the proof asks."""
        return max(self.outside()) * gap * (len(self.plates) + len(self.rules) + 1)


# ---- the puzzles ------------------------------------------------------------------------------

def rings_graph(n):
    """Ring k comes on or off when ring k-1 is on and all rings before that are off."""
    def steps(p):
        for k in range(n):
            if k == 0 or (p[k - 1] == 1 and not any(p[:k - 1])):
                yield p[:k] + (1 - p[k],) + p[k + 1:]
    return grow([(0,) * n], steps)


def rings(n, name):
    """Plate r says that the ring is on. Plate h, for half way, goes first and comes back last."""
    plates = ["r1"] + [f"{c}{k}" for k in range(2, n + 1) for c in "hr"]
    rules = []
    for k in range(2, n + 1):
        rules.append(f"h{k} -r{k}")
        rules.append(f"-h{k} r{k} r{k-1}")
        rules += [f"-h{k} r{k} -{'h' if j > 1 else 'r'}{j}" for j in range(1, k - 1)]
    return Box(name, " ".join(plates), rules, lambda s: tuple(s[f"r{k}"] for k in range(1, n + 1)),
               rings_graph(n), (1,) * n, lambda p: not any(p))


def hanoi_graph(n):
    """p[i] is the peg of disc i, disc 0 being the smallest."""
    def steps(p):
        for i in range(n):
            for q in range(3):
                if q != p[i] and not any(p[j] in (p[i], q) for j in range(i)):
                    yield p[:i] + (q,) + p[i + 1:]
    return grow([(0,) * n], steps)


def hanoi(n):
    """A larger disc has one plate per peg. Between two pegs it holds both of them. It may be there
    only while every smaller disc holds the third peg. The smallest disc needs just two plates and
    must really stand on the third peg, not between."""
    away = {"a": ["-y"], "b": ["-x", "y"], "c": ["x", "y"]}
    rules = [f"a{i} b{i} c{i}" for i in range(2, n + 1)]
    for i in range(2, n + 1):
        for one, two, rest in ("abc", "bca", "cab"):
            rules += [f"-{one}{i} -{two}{i} {l}" for l in away[rest]]
            rules += [f"-{one}{i} -{two}{i} {rest}{j}" for j in range(2, i)]

    def read(s):
        first = 1 + s["x"] if s["y"] else 0
        return (first,) + tuple("abc?".index(next((c for c in "abc" if s[f"{c}{i}"]), "?"))
                                for i in range(2, n + 1))
    return Box(f"Tower of Hanoi, {n} discs",
               "x y " + " ".join(f"{c}{i}" for i in range(2, n + 1) for c in "abc"), rules, read,
               hanoi_graph(n), (0,) * n, lambda p: p == (2,) * n)


def slide_graph(wide):
    """Tiles on a board two rows high with one empty cell. p[i] is the (row, column) of tile i."""
    cells = list(product(range(2), range(wide)))

    def steps(p):
        for i, (r, c) in enumerate(p):
            for q in ((1 - r, c), (r, c - 1), (r, c + 1)):
                if q in cells and q not in p:
                    yield p[:i] + (q,) + p[i + 1:]
    return grow(permutations(cells, 2 * wide - 1), steps)


def slide22():
    rules = []
    for i, j in combinations("123", 2):
        k = f"h{i}{j}"
        rules += [f"-{k} r{i} r{j}", f"-{k} -r{i} -r{j}", f"{k} c{i} c{j}", f"{k} -c{i} -c{j}"]
    plates = "r1 c1 r2 c2 r3 c3 h12 h13 h23"
    return Box("Sliding tiles, 2 by 2", plates, rules,
               lambda s: tuple((s[f"r{i}"], s[f"c{i}"]) for i in "123"), slide_graph(2),
               ((1, 0), (0, 0), (1, 1)), lambda p: p == ((0, 1), (1, 1), (0, 0)),
               ["h12", "h13", "h23"])


def slide23():
    """A tile has one plate for its row and two for its column: p is at 1 right of the first column and
    q right of the second. Three helpers per pair of tiles say why the two are not in one cell."""
    rules, helpers = [f"p{i} -q{i}" for i in "12345"], []
    for i, j in combinations("12345", 2):
        d, left, right = f"d{i}{j}", f"l{i}{j}", f"l{j}{i}"
        helpers += [d, left, right]
        rules += [f"{d} {left} {right}", f"-{d} r{i} r{j}", f"-{d} -r{i} -r{j}"]
        for h, a, b in ((left, i, j), (right, j, i)):
            rules += [f"-{h} -q{a}", f"-{h} p{b}", f"-{h} -p{a} q{b}"]
    plates = " ".join(f"r{i} p{i} q{i}" for i in "12345") + " " + " ".join(helpers)
    home = tuple(product(range(2), range(3)))[:5]
    return Box("Sliding tiles, 2 by 3", plates, rules,
               lambda s: tuple((s[f"r{i}"], s[f"p{i}"] + s[f"q{i}"]) for i in "12345"),
               slide_graph(3), ((1, 0), (1, 1), (1, 2), (0, 0), (0, 1)), lambda p: p == home, helpers)


def line_graph(places, allowed):
    """Parts that stand at places 0, 1, 2, ... and move one at a time to the next place."""
    spots = [p for p in product(*map(range, places)) if allowed(p)]

    def steps(p):
        for i, step in product(range(len(p)), (-1, 1)):
            q = p[:i] + (p[i] + step,) + p[i + 1:]
            if 0 <= q[i] < places[i] and allowed(q):
                yield q
    return grow(spots, steps)


def rush_hour():
    """A 4 by 4 board. A car is two cells long and moves one cell at a time. Plate u says that it has
    left its first place, plate v that it is at its last. Car 1 wants to leave on the right."""
    cars = [("row", 1), ("row", 2), ("row", 3), ("column", 2), ("column", 3)]
    cover = lambda i, cell: [f"-u{i}", f"-v{i}", f"u{i}", f"v{i}"][cell]
    flip = lambda l: l[1:] if l[0] == "-" else "-" + l
    rules = [f"u{i} -v{i}" for i in range(1, 6)]
    meet = [(i, j, r, c) for i, (way, r) in enumerate(cars, 1) if way == "row"
            for j, (other, c) in enumerate(cars, 1) if other == "column"]
    rules += [f"{flip(cover(i, c))} {flip(cover(j, r))}" for i, j, r, c in meet]
    clear = lambda p: not any(p[i - 1] in (c - 1, c) and p[j - 1] in (r - 1, r) for i, j, r, c in meet)
    return Box("Rush Hour, 4 by 4, 5 cars", " ".join(f"u{i} v{i}" for i in range(1, 6)), rules,
               lambda s: tuple(s[f"u{i}"] + s[f"v{i}"] for i in range(1, 6)),
               line_graph((3,) * 5, clear), (0, 2, 2, 0, 0), lambda p: p[0] == 2)


def wolf():
    """Plates w, g and c show the banks of the wolf, the goat and the cabbage. Plate h is at 1 while
    wolf and cabbage are on one bank and the goat may wait alone. The farmer's bank follows."""
    def steps(p):
        for i in range(4):
            if p[i] == p[0]:
                q = tuple(1 - x if j in (0, i) else x for j, x in enumerate(p))
                if q[0] == q[2] or q[2] not in (q[1], q[3]):
                    yield q

    def read(s):
        load = (s["w"], s["g"], s["c"])
        far = load in ((0, 1, 0), (1, 1, 1)) if s["h"] else sum(load) == 2
        return (int(far),) + load
    rules = ["-h w -c", "-h -w c", "w g x", "-x h c", "-w -g y", "-y h -c"]
    return Box("Wolf, goat and cabbage", "h w g c x y", rules, read, grow([(0,) * 4], steps),
               (0,) * 4, lambda p: p == (1,) * 4, ["x", "y"])


def crossed_bars():
    """Three notched bars cross in pairs. Bars A and B have places 0, 1, 2. The key K has 0, 1, 2 and
    at 3 it is out. B passes its middle only with A at 2. K passes 2 only with A at 0 and B at 2."""
    def allowed(p):
        a, b, k = p
        return (b != 1 or a == 2) and (k != 2 or (a == 0 and b == 2))
    rules = ["a1 -a2", "b1 -b2", "k1 -k2", "k2 -k3", "-b1 b2 a2", "-k2 k3 -a1", "-k2 k3 b2"]
    return Box("Three crossed bars", "a1 a2 b1 b2 k1 k2 k3", rules,
               lambda s: (s["a1"] + s["a2"], s["b1"] + s["b2"], s["k1"] + s["k2"] + s["k3"]),
               line_graph((3, 3, 4), allowed), (0, 0, 0), lambda p: p[2] == 3)


# ---- the table --------------------------------------------------------------------------------

# ---- one setting for each position ------------------------------------------------------------

def small_codes(graph, root, n):
    """All ways to give each position one setting of n plates so that two settings differ in one plate
    exactly when the positions are one move apart. The root gets 0 and plates are numbered as used."""
    order, parent, at = [root], {root: root}, {root: 0}
    for p in order:
        for q in sorted(graph[p]):
            if q not in parent:
                parent[q] = p
                order.append(q)

    def go(i, used):
        if i == len(order):
            yield dict(at)
            return
        p = order[i]
        for d in range(min(n, used + 1)):
            x = at[parent[p]] ^ 1 << d
            if all(x != y and ((x ^ y).bit_count() == 1) == (q in graph[p]) for q, y in at.items()):
                at[p] = x
                yield from go(i + 1, max(used, d + 1))
                del at[p]
    return go(1, 0)


def fits(settings, n):
    """Can rules that read at most three plates forbid exactly the other settings?"""
    threes = [sum(1 << i for i in c) for c in combinations(range(n), 3)]
    seen = {m: {s & m for s in settings} for m in threes}
    return all(x in settings or any(x & m not in seen[m] for m in threes) for x in range(1 << n))


def fewest_rules(settings, n):
    """A shortest list of rules on at most three plates that leaves exactly these settings, by an
    integer program (needs scipy). None when there is no such list."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    settings, rules, kills = set(settings), [], []
    bad = [x for x in range(1 << n) if x not in settings]
    for k in (1, 2, 3):
        for c in combinations(range(n), k):
            m = sum(1 << i for i in c)
            seen = {s & m for s in settings}
            for v in {x & m for x in bad} - seen:
                rules.append([(i, 1 - (v >> i & 1)) for i in c])
                kills.append([x & m == v for x in bad])
    if not fits(settings, n):
        return None
    table = np.unique(np.array(kills, float).T, axis=0)
    best = milp(np.ones(len(rules)), constraints=LinearConstraint(table, 1, np.inf),
                integrality=np.ones(len(rules)), bounds=Bounds(0, 1))
    assert best.status == 0, best.message
    return [rules[i] for i in np.nonzero(best.x > .5)[0]]


def smallest(box, most=8):
    """Fewest plates with one setting for each position, and then the fewest rods over all such codes.
    Returns plates, number of codes, rods, one best rule list and its code."""
    for n in range(2, most + 1):
        codes = {frozenset(c.values()): c for c in small_codes(box.graph, box.start, n)}
        found = [(fewest_rules(s, n), c) for s, c in codes.items() if fits(s, n)]
        if found:
            rules, code = min(found, key=lambda f: len(f[0]))
            return n, len(codes), len(rules), rules, [code[p] for p in sorted(box.graph)]
    return None


def small(box, rules, code):
    """The same puzzle in a code with one setting for each position, listed in sorted order."""
    names = "abcdefg"[:max(code).bit_length()]
    back = dict(zip(code, sorted(box.graph)))
    return Box(box.name, " ".join(names), rules.split(", "),
               lambda s: back[sum(s[c] << i for i, c in enumerate(names))], box.graph, box.start, box.goal)


def half22():
    """The 12 positions of the 2 by 2 tiles that can be reached, a single ring."""
    box = slide22()
    box.graph = grow([box.start], box.graph.get)
    box.name = "Sliding tiles, 2 by 2, one half"
    return box


def railway():
    """Two engines on a Y of track swap places. Places 1, 2, 3 are the arms and 0 is the junction.
    The 12 positions form a single ring, as for the 2 by 2 tiles."""
    def steps(p):
        for i in (0, 1):
            for q in (1, 2, 3) if p[i] == 0 else (0,):
                if q != p[1 - i]:
                    yield (q, p[1]) if i == 0 else (p[0], q)
    return Box("Two engines on a Y", "", [], None, grow([(1, 2)], steps), (1, 2), lambda p: p == (2, 1))


BOXES = {
    "rings3": lambda: rings(3, "Chinese rings, 3 rings"),
    "rings5": lambda: rings(5, "Chinese rings, 5 rings"),
    "spin": lambda: rings(7, "Spin-Out, 7 dials"),
    "hanoi3": lambda: hanoi(3),
    "hanoi4": lambda: hanoi(4),
    "slide22": slide22,
    "slide23": slide23,
    "rush": rush_hour,
    "wolf": wolf,
    "bars": crossed_bars,
    "rings3s": lambda: small(rings(3, "Chinese rings, 3 rings"), "a b -c, a -b -d, -a -b d, b c -d",
                             [11, 6, 5, 1, 15, 2, 13, 0]),
    "slide22s": lambda: small(half22(), "-a -b, d -e, a b -c, c -d e",
                              [14, 6, 30, 25, 24, 26, 1, 0, 2, 5, 29, 13]),
    "railway": lambda: small(railway(), "-a -b, d -e, a b -c, c -d e",
                             [25, 1, 14, 2, 0, 6, 26, 24, 30, 13, 29, 5]),
    "rushs": lambda: small(
        rush_hour(), "d -g, -a b -e, a -c f, a -d f, a e -f, -b c -f, b -e f, b e -g, c -f g",
        [23, 31, 95, 55, 63, 127, 54, 62, 126, 7, 15, 79, 39, 47, 111, 5, 13, 37, 45, 19, 27, 91, 3,
         11, 75, 1, 9, 18, 2, 0, 52, 60, 124, 120]),
    "wolfs": lambda: small(wolf(), "a -b, b c -d, b -c d, c d -e, -c -d e",
                           [0, 23, 3, 27, 29, 1, 7, 31, 11, 28]),
    "barss": lambda: small(
        crossed_bars(), "-a b -c, a c -f, b -c f, -b -d -f, c -d e, d e -f, d -e f",
        [0, 1, 44, 24, 25, 57, 49, 2, 3, 60, 26, 27, 51, 6, 7, 52, 14, 15, 54, 30, 31, 55]),
}


def row(box):
    """Plates, of them helpers, rods, reads per rod, positions, legal settings, shortest solution and
    the longest side of the proved box in millimetres."""
    settings = box.check()
    reads = [len(r) for r in box.rules]
    return (len(box.plates), len(box.helpers), len(box.rules), f"{min(reads)} to {max(reads)}",
            len(box.graph), settings, distance(box.graph, box.start, box.goal), round(box.length_mm()))


if __name__ == "__main__":
    chosen = sys.argv[1:] or list(BOXES)
    print("box | plates | helpers | rods | reads | positions | settings | shortest | longest side mm")
    for name in chosen:
        box = BOXES[name]()
        print(box.name, *row(box), sep=" | ")
        if sys.argv[1:]:
            print("plates:", " ".join(box.plates), *(" ".join(r) for r in box.rules), sep="\n  ")
