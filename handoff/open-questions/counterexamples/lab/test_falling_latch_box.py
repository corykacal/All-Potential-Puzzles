"""The falling latch joined to plates and rods: exhaustive searches with whole cubes and with rules.

Axes as in proofs/PlatesOnRods.lean: plates slide along y, rods shift along x and z, z points up.
A turn is a push of a group of parts by one cube, after which the pawl falls as far as it can.
"""
from itertools import combinations, product

DIRS = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
DOWN = (0, 0, -1)


def move(cells, d):
    return frozenset((x + d[0], y + d[1], z + d[2]) for x, y, z in cells)


# ---------------------------------------------------------------- shapes of PlatesOnRods.lean
def plates_on_rods(n, rules):
    """Hollow, plates and rods. A rule is a list of at most three pairs (plate, wanted value)."""
    m = len(rules)
    pick = [(c * 3)[:3] for c in rules]

    def window(x, z):
        return 0 <= x < 8 * m and 2 <= x % 8 <= 3 and 0 <= z <= 1

    def hollow(x, y, z):
        if 0 <= y < 3 * n and y % 3 and -1 - y // 3 <= x <= 8 * m and -1 <= z <= 3 + n - y // 3:
            return True
        if 0 <= y <= 3 * n and y % 3 == 0 and window(x, z):
            return True
        if y in (-1, 3 * n + 1) and 0 <= x < 8 * m and 2 <= x % 8 <= 5 and 0 <= z <= 1:
            return True
        if y <= -2 and -1 - x // 8 <= y and window(x, z):
            return True
        return 3 * n + 2 <= y <= 3 * n + m - x // 8 and window(x, z)

    box = [(x, y, z) for x in range(-n - 2, 8 * m + 2) for y in range(-m - 3, 3 * n + m + 3)
           for z in range(-2, n + 5)]
    room = {c for c in box if hollow(*c)}
    plates = []
    for i in range(n):
        cells = set()
        for x in range(-1 - i, 8 * m + 1):
            for z in range(-1, 4 + n - i):
                r, a = x // 8, x % 8
                names = [0 <= r < m and pick[r][k][0] == i for k in range(3)]
                if (x < 0 or x == 8 * m or z == -1 or z >= 2 or a >= 6
                        or ((a <= 1 or a >= 4) and not any(names)) or (a == 0 and z == 0 and names[0])
                        or (a == 5 and z == 0 and names[1]) or (a in (0, 5) and z == 1 and names[2])):
                    cells.add((x, 3 * i + 1, z))
        plates.append(cells)
    rods = []
    for r, c in enumerate(rules):
        cells = {(8 * r + 2, y, 0) for y in range(-1 - r, 3 * n + m - r + 1)}
        cells |= {(8 * r + a, y, 0) for a in (3, 4) for y in (-1, 3 * n + 1)}
        for i, want in c:
            cells |= {(8 * r + a, 3 * i + (1 if want else 2), 0) for a in (0, 1, 3, 4)}
        rods.append(cells)
    return room, plates, rods


def add_pocket(room, plates, m, tall=True):
    """Plate 0 is the latch, plate 1 the button. Adds a lifter and a pawl beside the box.

    The pawl is a post with a foot, and the lifter is a bar with a post below. The posts are higher
    than every chamber of the box, so neither part fits anywhere else. With tall=False they are short."""
    e, h = 8 * m, len(plates) + 6 if tall else 2
    plates[0] |= {(e + 1, 1, 0), (e + 2, 1, 0)}
    plates[1] |= {(e + 1, 4, 0), (e + 2, 4, 0), (e + 3, 4, 0)}
    lifter = {(e + 3, y, -1) for y in range(1, 5)} | {(e + 3, 1, -z) for z in range(1, h)}
    pawl = {(e + 2, 1, z) for z in range(1, h + 1)} | {(e + 3, 1, 1)}          # drawn lifted
    extra = {(e + a, y, 0) for a in (1, 2) for y in (1, 2)}
    extra |= {(e + a, y, 0) for a in (1, 2, 3) for y in (4, 5)}
    extra |= {(e + 3, y, z) for y in range(1, 5) for z in (-1, 0)}
    extra |= {(e + 2, 1, z) for z in range(h + 1)} | {(e + 3, 1, z) for z in range(1 - h, 2)}
    room |= extra
    return lifter, pawl


class Solid:
    def __init__(self, room, parts, pawl, down=DOWN):
        self.room, self.parts, self.pawl, self.down = room, [frozenset(p) for p in parts], pawl, down
        self.cache = {}

    def at(self, p, d):
        k = (p, d)
        if k not in self.cache:
            c = move(self.parts[p], d)
            self.cache[k] = c if c <= self.room else None
        return self.cache[k]

    def all_fits(self):
        """Every arrangement, each part shifted by any whole numbers."""
        lists = []
        for p, cells in enumerate(self.parts):
            a = min(cells)
            shifts = {(x - a[0], y - a[1], z - a[2]) for x, y, z in self.room}
            lists.append([d for d in shifts if self.at(p, d) is not None])
        order = sorted(range(len(lists)), key=lambda p: len(lists[p]))
        out = []

        def go(k, used, sofar):
            if k == len(order):
                out.append(tuple(sofar[p] for p in range(len(order))))
                return
            p = order[k]
            for d in lists[p]:
                c = self.at(p, d)
                if not (c & used):
                    sofar[p] = d
                    go(k + 1, used | c, sofar)
                    del sofar[p]
        go(0, frozenset(), {})
        return out

    def fall(self, a, fits):
        g = self.down
        while True:
            d = a[self.pawl]
            b = list(a)
            b[self.pawl] = (d[0] + g[0], d[1] + g[1], d[2] + g[2])
            b = tuple(b)
            if b not in fits:
                return a
            a = b

    def turns(self, a, fits, groups):
        for s in groups:
            for g in DIRS:
                b = list(a)
                for p in s:
                    b[p] = (a[p][0] + g[0], a[p][1] + g[1], a[p][2] + g[2])
                b = tuple(b)
                if b in fits:
                    yield self.fall(b, fits)


def closure(start, step):
    seen, todo = {start}, [start]
    while todo:
        for b in step[todo.pop()]:
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return seen


def study(solid, n, rules, groups, pawl_plate=False):
    """Returns what the visible plates can do: the set of visible steps (s, t)."""
    fits = set(solid.all_fits())
    rest = {a for a in fits if solid.fall(a, fits) == a}
    for a in fits:
        for i in range(n):
            assert a[i] in ((0, 0, 0), (0, 1, 0)), "a plate left its two places"
    see = {a: tuple(a[i][1] for i in range(n)) for a in rest}
    step = {a: set(solid.turns(a, fits, groups)) for a in rest}
    return fits, rest, see, step


def solid_join():
    for rules in ([[(1, 0), (2, 1)]], [[(0, 0), (1, 0), (2, 1)]],
                  [[(1, 0), (2, 1)], [(0, 1), (2, 0)]]):
        n, m = 3, len(rules)
        room, plates, rods = plates_on_rods(n, rules)
        lifter, pawl = add_pocket(room, plates, m)
        parts = plates + rods + [lifter, pawl]
        top = len(parts) - 1
        groups = [s for k in range(1, len(parts) + 1) for s in combinations(range(len(parts)), k)
                  if s != (top,)]
        legal = {s for s in product((0, 1), repeat=n) if all(any(s[i] == v for i, v in c) for c in rules)}
        for down in DIRS:
            solid = Solid(room, parts, top, down)
            fits, rest, see, step = study(solid, n, rules, groups)
            steps = {(see[a], see[b]) for a in rest for b in step[a] if see[a] != see[b]}
            escape = any(s[0] == 1 and t[0] == 0 and s[1] == 0 for s, t in steps)
            if down == DOWN:
                assert set(see.values()) == legal
                want = {(s, t) for s in legal for t in legal if sum(x != y for x, y in zip(s, t)) == 1
                        and not (s[0] == 1 and t[0] == 0 and s[1] == 0)}
                one = {(s, t) for s, t in steps if sum(x != y for x, y in zip(s, t)) == 1}
                assert one == want, (one ^ want)
                # a push may take several plates along, but never the latch plate out with the button out
                assert not escape
                # every allowed step is possible from every arrangement at rest, after hidden turns only
                for a in rest:
                    quiet = {x: {y for y in step[x] if see[y] == see[x]} for x in rest}
                    reach = closure(a, quiet)
                    assert all(see[x] == see[a] for x in reach)
                    assert {x for x in rest if see[x] == see[a]} == reach
                    assert {see[y] for x in reach for y in step[x]} - {see[a]} >= \
                        {t for s, t in want if s == see[a]}
                # one part at a time: the lifter cannot carry the pawl
                alone = {a: set(solid.turns(a, fits, [(p,) for p in range(top)])) for a in rest}
                fallen = [a for a in rest if a[top][2] < 0]
                assert fallen and all(see[x][0] == 1 for a in fallen for x in closure(a, alone))
                print(f"  rules {rules}: {len(parts)} parts, {len(fits)} arrangements, {len(rest)} at rest,"
                      " latch rule exact; if nothing may carry the pawl, it stays down for ever")
            else:
                assert escape
        print("    weight in each of the five other directions: the latch comes out with the button out")


def solid_naive():
    """The pawl is a plate of the box and two rods carry its two rules."""
    rules = [[(2, 1), (0, 1)], [(2, 1), (1, 0)]]
    room, plates, rods = plates_on_rods(3, rules)
    solid = Solid(room, plates + rods, 2, (0, -1, 0))
    groups = [s for k in range(1, 6) for s in combinations(range(5), k) if s != (2,)]
    fits, rest, see, step = study(solid, 3, rules, groups)
    bad = [(a, b) for a in rest for b in step[a] if see[a][0] == 1 and see[b][0] == 0 and see[a][1] == 0]
    assert bad
    start = [a for a in rest if see[a][:2] == (0, 0)]
    way = None
    for a in start:                                    # latch in, latch out, button never moved
        for b in step[a]:
            if see[b][:2] == (1, 0):
                for c in step[b]:
                    if see[c][:2] == (0, 0) and way is None:
                        way = [a, b, c]
    assert way
    print(f"  pawl as a plate behind two rods: {len(fits)} arrangements, {len(rest)} at rest. Latch in and out,"
          " button never pressed. Places of latch, button, pawl, rods:")
    for a in way:
        print("   ", a)


# ---------------------------------------------------------------- all puzzles on three positions
def routes(edges, n, kmax):
    now = {p: {p} for p in range(n)}
    out = [dict(now)]
    for _ in range(kmax):
        now = {p: {q for r in now[p] for (a, q) in edges if a == r} for p in range(n)}
        out.append(now)
    return out


def machine(edges, n, kind, kmax=5):
    """States (left row, right row, latch, button, lifter, pawl, props). Returns shown routes."""
    subsets = [s for s in range(1, 1 << n)]
    single = {1 << i for i in range(n)}

    def legal(l, r, la, bu):
        if la == 0 and l not in single or la == 1 and r not in single:
            return False
        if kind != "free button" and bu and r & ~l:
            return False
        return all(u == v or (u, v) in edges for u in range(n) if l >> u & 1 for v in range(n) if r >> v & 1)

    core = [(l, r, la, bu) for l in subsets for r in subsets for la in (0, 1) for bu in (0, 1)
            if legal(l, r, la, bu)]
    cores = set(core)

    def hidden(c):
        la, bu = c[2], c[3]
        if kind == "rod":       # lifter, pawl, and the place of a rod for "pawl up or latch in"
            return [(f, p, x) for f in (0, 1) for p in (0, 1) for x in (0, 1)
                    if (not f or bu) and (p or not f) and (la if x else p)]
        return [(f, p) for f in (0, 1) for p in (0, 1) if (not f or bu) and (p or (la and not f))]

    def fall(c, h):
        d = (h[0], 0) + h[2:]
        return d if d in hidden(c) else h

    states = [(c, h) for c in core for h in hidden(c) if fall(c, h) == h]
    index = {s: i for i, s in enumerate(states)}

    def after(c, h):
        for i in range(n):
            for d in ((c[0] ^ 1 << i, c[1], c[2], c[3]), (c[0], c[1] ^ 1 << i, c[2], c[3])):
                if d in cores and h in hidden(d):
                    yield d, fall(d, h)
        for d in ((c[0], c[1], 1 - c[2], c[3]), (c[0], c[1], c[2], 1 - c[3])):
            if d in cores and h in hidden(d):
                yield d, fall(d, h)
        more = [(1 - h[0], 1) + h[2:], (1 - h[0], h[1]) + h[2:]]   # the lifter carries the pawl
        if kind == "rod":
            more.append((h[0], h[1], 1 - h[2]))
        for g in more:
            if g in hidden(c):
                yield c, fall(c, g)

    def shown(c):
        row = c[1] if c[2] else c[0]
        return (row & -row).bit_length() - 1

    see = [shown(c) for c, _ in states]
    quiet = [set() for _ in states]
    loud = [set() for _ in states]
    for i, (c, h) in enumerate(states):
        for t in after(c, h):
            j = index[t]
            (quiet if see[j] == see[i] else loud)[i].add(j)
    reach = [closure(i, quiet) for i in range(len(states))]
    masks = [sum(1 << j for j in r) for r in reach]
    turn = []
    for r in reach:
        x = 0
        for j in r:
            for k in loud[j]:
                x |= masks[k]
        turn.append(x)
    result = []
    full = [sum(1 << j for j in range(len(states)) if see[j] == q) for q in range(n)]
    now = masks[:]
    for k in range(kmax + 1):
        table = {}
        for i in range(len(states)):
            by = [now[i] & c for c in full]
            ends = set()
            for q in range(n):
                if by[q] == full[q]:
                    ends.add(q)
                else:
                    assert by[q] == 0, "some arrangements only"
            assert table.setdefault(see[i], ends) == ends, "depends on hidden parts"
        result.append(table)
        nxt = []
        for i in range(len(states)):
            x, rest_, acc = now[i], now[i], 0
            while rest_:
                low = rest_ & -rest_
                acc |= turn[low.bit_length() - 1]
                rest_ ^= low
            nxt.append(acc)
        now = nxt
    return result


def puzzles():
    n = 3
    arcs = [(a, b) for a in range(n) for b in range(n) if a != b]
    count = {"lifter": 0, "rod": 0, "free button": 0}
    oneway = 0
    for bits in range(1 << len(arcs)):
        edges = {arcs[i] for i in range(len(arcs)) if bits >> i & 1}
        both = edges | {(b, a) for a, b in edges}
        oneway += both != edges
        for kind in count:
            want = routes(edges if kind == "lifter" else both, n, 5)
            got = machine(edges, n, kind)
            assert got == want, (kind, edges)
            count[kind] += 1
    print(f"  {1 << len(arcs)} puzzles on three named positions, {oneway} with a one-way move, 0 to 5 moves,"
          " all pairs of arrangements at rest")
    print("    lifter and pawl touch the plates: exactly the puzzle")
    print("    a rod between latch plate and pawl: the puzzle with every move made reversible")
    print("    button in no rule: the puzzle with every move made reversible")


# ---------------------------------------------------------------- weight on every part
def heavy_rods():
    """One rule a or b or c with one rod. Places (side, up): choice a at (0,0), b at (1,0), c at (0,1), (1,1)."""
    need = {(0, 0): 0, (1, 0): 1, (0, 1): 2, (1, 1): 2}
    legal = [s for s in product((0, 1), repeat=3) if any(s)]
    for name, fall_to in (("up is up", 0), ("upside down", 1)):
        def settle(s, w):
            v = (w[0], fall_to)
            return v if s[need[v]] else w
        rest = [(s, w) for s in legal for w in need if s[need[w]] and settle(s, w) == w]
        step = {}
        for s, w in rest:
            out = set()
            for i in range(3):
                t = tuple(x ^ (j == i) for j, x in enumerate(s))
                if t in legal and t[need[w]]:
                    out.add((t, settle(t, w)))
            for v in ((1 - w[0], w[1]), (w[0], 1 - w[1])):
                if s[need[v]]:
                    out.add((s, settle(s, v)))
            step[s, w] = out
        seen = {x: {s for s, _ in closure(x, step)} for x in rest}
        worst = min(seen, key=lambda x: (len(seen[x]), x))
        assert len(seen[worst]) < len(legal)
        print(f"  {name}: from plates {worst[0]} and rod {worst[1]} only {len(seen[worst])} of {len(legal)}"
              f" legal positions can be reached, missing {sorted(set(legal) - seen[worst])}")

    # the same with whole cubes: three plates, one rod, parts pushed one at a time, and the rod falls
    room, plates, rods = plates_on_rods(3, [[(0, 1), (1, 1), (2, 1)]])
    for name, down in (("up is up", DOWN), ("upside down", (0, 0, 1))):
        solid = Solid(room, plates + rods, 3, down)
        fits, rest, see, step = study(solid, 3, None, [(p,) for p in range(4)])
        least = min(len({see[x] for x in closure(a, step)}) for a in rest)
        print(f"  {name}, whole cubes: {len(fits)} arrangements, {len(rest)} at rest, at worst {least} of"
              f" {len(set(see.values()))} legal positions can be reached")
        assert least == (6 if name == "up is up" else 4)


if __name__ == "__main__":
    print("Solid box with latch plate, button plate, a third plate, rods, one lifter and one pawl")
    solid_join()
    print("Solid box in which the pawl is one more plate")
    solid_naive()
    print("All puzzles on three positions")
    puzzles()
    print("Box of plates and rods when the rods fall too, one rule a or b or c")
    heavy_rods()
    print("all checks passed")
