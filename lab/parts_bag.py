#!/usr/bin/env python3
"""One bag of standard parts for every puzzle of plates and rods.

    python -B lab/parts_bag.py            census of the old box, then all checks of the rack
    python -B lab/parts_bag.py --quick    fewer random lists of rules

Part 1 cuts the solids of proofs/PlatesOnRods.lean into modules, one for each pair of a plate
(or a wall) and a rod, and counts the shapes that occur. Their number grows with the puzzle.

Part 2 builds the rack of proofs/PartsBag.lean from three shapes: a tile, a bar and a cube. It
tries every unit push of every group of parts, starting from every legal setting, and compares
what the rack does with the rules. It knows nothing about the proof. It also tries every smaller
hole in the tile and reports that none of them works.

A rule is a list of at most three pairs (piece, side). It asks that one of the pieces is on the
given side. All parts are unions of unit cubes on the integer grid. Real gaps are not tested.
"""
import itertools, random, sys

# ---------------------------------------------------------------- the rules

def sharp_rules(n):
    """All rules with one to three different letters and without a letter and its opposite."""
    letters = [(i, b) for i in range(n) for b in (False, True)]
    for k in (1, 2, 3):
        for c in itertools.permutations(letters, k):
            if all((i, not b) not in c for i, b in c):
                yield list(c)

def meets(rules, s):
    return all(any(s[i] == b for i, b in c) for c in rules)

def distances(rules, n, start):
    """Number of moves from `start` to every setting that the puzzle can reach."""
    far, todo = {start: 0}, [start]
    for s in todo:
        for i in range(n):
            t = s[:i] + (not s[i],) + s[i + 1:]
            if t not in far and meets(rules, t):
                far[t] = far[s] + 1
                todo.append(t)
    return far

def choice(c, k):
    return (c + c + c)[k]

# ---------------------------------------------------------------- the old box, cut into modules

def old_modules(n, rules, walls_too):
    """Shapes of the modules of PlatesOnRods.lean, as sets of cells counted from a grid corner.
    The walls do not depend on the rules, only on their number."""
    m = len(rules)
    stop = lambda r, k, i: choice(rules[r], k)[0] == i
    named = lambda r, i: any(stop(r, k, i) for k in range(3))
    window = lambda x, z: 0 <= x < 8 * m and 2 <= x % 8 <= 3 and 0 <= z <= 1
    def hollow(x, y, z):
        return ((0 <= y < 3 * n and y % 3 and -1 - y // 3 <= x <= 8 * m and -1 <= z <= 3 + n - y // 3)
                or (0 <= y <= 3 * n and y % 3 == 0 and window(x, z))
                or (y in (-1, 3 * n + 1) and 0 <= x < 8 * m and 2 <= x % 8 <= 5 and 0 <= z <= 1)
                or (y <= -2 and -1 - x // 8 <= y and window(x, z))
                or (3 * n + 2 <= y <= 3 * n + m - x // 8 and window(x, z)))
    def plate(i, x, z):
        if not (-1 - i <= x <= 8 * m and -1 <= z <= 3 + n - i):
            return False
        r, c = x // 8, x % 8
        return (x < 0 or x == 8 * m or z == -1 or z >= 2 or c >= 6
                or ((c <= 1 or c >= 4) and not named(r, i))
                or (c == 0 and z == 0 and stop(r, 0, i)) or (c == 5 and z == 0 and stop(r, 1, i))
                or (c in (0, 5) and z == 1 and stop(r, 2, i)))
    def arm(r, y):
        return any(y == 3 * i + (1 if b else 2) for i, b in rules[r])
    def rod(r, c, y):
        return ((c == 2 and -1 - r <= y <= 3 * n + m - r) or (y in (-1, 3 * n + 1) and c in (3, 4))
                or (arm(r, y) and c in (0, 1, 3, 4)))
    plates, rods, walls = set(), set(), set()
    for i in range(n):
        for lane in range(-1, m + 1):
            plates.add(frozenset((x - 8 * lane, z) for x in range(8 * lane, 8 * lane + 8)
                                 for z in range(-1, 4 + n) if plate(i, x, z)))
    for r in range(m):
        for j in range(-(m // 3) - 2, n + m // 3 + 2):
            rods.add(frozenset((c, y - 3 * j) for c in range(8) for y in range(3 * j, 3 * j + 3)
                               if rod(r, c, y)))
    ylo, yhi, zhi = -m - 1, 3 * n + m + 1, 4 + n
    for lane in range(-(n // 8) - 2, m + 1) if walls_too else ():
        for j in range(ylo // 3, yhi // 3 + 1):
            walls.add(frozenset((x - 8 * lane, y - 3 * j, z)
                                for x in range(max(8 * lane, -n - 1), min(8 * lane + 8, 8 * m + 2))
                                for y in range(max(3 * j, ylo), min(3 * j + 3, yhi + 1))
                                for z in range(-2, zhi + 1) if not hollow(x, y, z)))
    return [s - {frozenset()} for s in (plates, rods, walls)]

def census():
    print("1. Modules of the box in PlatesOnRods.lean, over all rules of one to three letters")
    print("   pieces rules | plate shapes  rod shapes  wall shapes")
    for n, m in ((3, 1), (3, 2), (3, 4), (4, 1), (4, 2), (4, 4), (5, 2)):
        total = [set(), set(), set()]
        for c in sharp_rules(n):
            for a, b in zip(total, old_modules(n, [c] * m, not total[2])):
                a |= b
        print("   %6d %5d | %12d %11d %12d" % (n, m, *map(len, total)))

# ---------------------------------------------------------------- the rack of three shapes

HOLE = {(1, 1), (2, 1), (1, 2), (2, 2), (3, 2)}
SIDE = ((-1, 0), (1, 0), (0, 1))

def shapes(hole=HOLE):
    return {"tile": {(x, 0, z) for x in range(5) for z in range(4) if (x, z) not in hole},
            "bar": {(0, y, 0) for y in range(3)}, "cube": {(0, 0, 0)}}

def frame(n, lanes):
    return ([("tile", (5 * r, 3 * j, 0)) for j in range(n + 1) for r in range(lanes)]
            + [("bar", (x, 3 * j - 1, z)) for x, z in ((-1, 1), (5 * lanes, 1), (0, -1), (0, 4))
               for j in range(n + 1)])

def plate(i, lanes, handle):
    return ([("tile", (5 * r, 3 * i + 1, 0)) for r in range(lanes)]
            + ([("cube", (-1, 3 * i + 1, 3))] if handle else []))

def rod(n, r, c):
    x = 5 * r + 1
    at = [(k, y) for y in (-1, 3 * n + 1) for k in range(3)]
    at += [(k, 3 * i + (1 if b else 2)) for k in range(3) for i, b in [choice(c, k)]]
    return ([("bar", (x, 3 * j - 1, 1)) for j in range(n + 1)]
            + [("cube", (x + SIDE[k][0], y, 1 + SIDE[k][1])) for k, y in at])

def joined(copies, form):
    """The cubes of all copies. Fails if two copies overlap or if they are not all linked face
    to face."""
    sets = [{(x + a, y + b, z + c) for a, b, c in form[name]} for name, (x, y, z) in copies]
    cells = set().union(*sets)
    assert sum(map(len, sets)) == len(cells), "two copies overlap"
    near = lambda s: {(x + a, y + b, z + c) for x, y, z in s
                      for a, b, c in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))}
    done, left = near(sets[0]), list(range(1, len(sets)))
    while left:
        new = [k for k in left if sets[k] & done]
        assert new, "the copies are not all linked"
        for k in new:
            done |= near(sets[k])
        left = [k for k in left if k not in new]
    return cells

class Rack:
    """The frame is part 0. Parts 1 to n are the plates. The other parts are the rods."""
    def __init__(self, n, rules, lanes=None, hole=HOLE, handle=True):
        self.n, self.rules, self.lanes = n, rules, max(lanes or 0, len(rules), 1)
        self.hole, form = hole, shapes(hole)
        self.copies = [frame(n, self.lanes)] + [plate(i, self.lanes, handle) for i in range(n)]
        self.copies += [rod(n, r, c) for r, c in enumerate(rules)]
        self.cells = [joined(c, form) for c in self.copies]
        self.memo, self.next = {}, {}

    def clash(self, p, q, a, b):
        d = tuple(u - v for u, v in zip(a, b))
        if (p, q, d) not in self.memo:
            other = self.cells[q]
            self.memo[p, q, d] = any((x + d[0], y + d[1], z + d[2]) in other for x, y, z in self.cells[p])
        return self.memo[p, q, d]

    def fits(self, a):
        return not any(self.clash(p, q, a[p], a[q]) for p in range(1, len(a)) for q in range(p))

    def spots(self):
        return [(x - 1, z - 1) for x, z in self.hole]

    def assembled(self, a):
        return (a[0] == (0, 0, 0) and all(a[i] in ((0, 0, 0), (0, 1, 0)) for i in range(1, self.n + 1))
                and all(y == 0 and (x, z) in self.spots() for x, y, z in a[self.n + 1:]))

    def arrange(self, s, w):
        return ((0, 0, 0),) + tuple((0, int(b), 0) for b in s) + tuple((p, 0, q) for p, q in w)

    def read(self, a):
        return tuple(bool(d[1]) for d in a[1:self.n + 1])

    def pushes(self, a, groups):
        """All arrangements after one unit push, with the number of plates in the push. A part that
        would hit the frame cannot be in the group, so such groups are left out."""
        if (a, groups) in self.next:
            return self.next[a, groups]
        out, parts = [], range(1, len(a))
        for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            to = [None] + [(a[p][0] + d[0], a[p][1] + d[1], a[p][2] + d[2]) for p in parts]
            free = [p for p in parts if not self.clash(p, 0, to[p], a[0])]
            for m in range(1, (len(free) if groups else min(1, len(free))) + 1):
                for g in itertools.combinations(free, m):
                    if not any(self.clash(p, q, to[p], a[q]) for p in g for q in parts if q not in g):
                        b = tuple(to[p] if p in g else a[p] for p in range(len(a)))
                        assert self.assembled(b), "a part came out of its place"
                        out.append((b, sum(1 for p in g if p <= self.n)))
        self.next[a, groups] = out
        return out

    def explore(self, a, groups):
        """Everything that unit pushes can reach. A push costs one for each plate that it moves."""
        cost, buckets = {a: 0}, {0: [a]}
        while buckets:
            far = min(buckets)
            layer = buckets.pop(far)
            for a in layer:
                if cost[a] == far:
                    for b, add in self.pushes(a, groups):
                        if cost.get(b, 10 ** 9) > far + add:
                            cost[b] = far + add
                            (layer if add == 0 else buckets.setdefault(far + add, [])).append(b)
        return cost

    def stacks(self, a):
        """Taken by their lowest layer, all copies can come straight down, one after another."""
        form = shapes(self.hole)
        every = sorted(((y + a[p][1], name, (x + a[p][0], y + a[p][1], z + a[p][2]))
                        for p, cs in enumerate(self.copies) for name, (x, y, z) in cs))
        top = {}
        for low, name, (x, y, z) in every:
            mine = [(x + u, y + v, z + w) for u, v, w in form[name]]
            assert all(top.get((u, w), -10 ** 9) < low for u, v, w in mine), "a copy is in the way"
            for u, v, w in mine:
                top[u, w] = max(top.get((u, w), v), v)

    def counts(self):
        every = [name for cs in self.copies for name, _ in cs]
        return tuple(every.count(k) for k in ("tile", "bar", "cube"))

def check(n, rules, groups=False, lanes=None, hole=HOLE):
    """Compares the rack with the rules from every legal setting. Returns the number of
    arrangements."""
    rack, seen = Rack(n, rules, lanes, hole), 0
    m, k = len(rules), rack.lanes
    if hole == HOLE:
        assert rack.counts() == ((2 * n + 1) * k, (n + 1) * (m + 4), 9 * m + n)
    for s in itertools.product((False, True), repeat=n):
        starts = [rack.arrange(s, w) for w in itertools.product(rack.spots(), repeat=m)]
        starts = [a for a in starts if rack.fits(a)]
        assert bool(starts) == meets(rules, s), "the legal settings differ"
        if not starts:
            continue
        rack.stacks(starts[0])
        cost = rack.explore(starts[0], groups)
        seen += len(cost)
        assert all(a in cost for a in starts), "two places of the rods are not joined"
        best = {}
        for a, c in cost.items():
            best[rack.read(a)] = min(c, best.get(rack.read(a), c))
        assert best == distances(rules, n, s), "the number of moves differs"
    return seen

def smaller_holes():
    """Every smaller hole fails for some list of rules on three pieces."""
    tests = [[c] for c in ([(0, True)], [(0, True), (1, True)], [(0, True), (1, True), (2, True)],
                           [(0, False), (1, True), (2, True)], [(1, True), (0, True), (2, True)])]
    good = []
    area = [(x, z) for x in range(1, 4) for z in range(1, 3)]
    for size in range(1, 7):
        for hole in itertools.combinations(area, size):
            if (1, 1) not in hole:
                continue
            try:
                for t in tests:
                    check(3, t, hole=set(hole))
                good.append(hole)
            except AssertionError:
                pass
    return good

def main():
    quick = "--quick" in sys.argv
    random.seed(1)
    census()
    print("2. The rack made of a tile, a bar and a cube")
    for n in (3, 4):
        rules = list(sharp_rules(n))
        total = sum(check(n, [c], groups=True) for c in rules)
        print("   %d pieces, each of the %d single rules, all groups pushed: %d arrangements, all right"
              % (n, len(rules), total))
    for n, m, groups, runs in ((3, 2, True, 150), (3, 3, True, 25), (4, 2, True, 40), (4, 4, False, 12)):
        rules, total = list(sharp_rules(n)), 0
        for _ in range(runs // (5 if quick else 1)):
            total += check(n, [random.choice(rules) for _ in range(m)], groups, lanes=m + random.randint(0, 2))
        print("   %d pieces, %d rules, %d random lists, %s: %d arrangements, all right"
              % (n, m, runs // (5 if quick else 1), "all groups pushed" if groups else "one part at a time", total))
    print("   holes inside the same three by two cells that pass five test rules:")
    for hole in smaller_holes():
        print("     %d cells %s" % (len(hole), " ".join("%d,%d" % c for c in hole)))

if __name__ == "__main__":
    main()
