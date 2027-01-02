"""Independent checks for curvature_rule.py.  Standard library only.

All poses of a machine are rebuilt from its contacts.  Exactness, links, components and
independent loops are computed from the poses and compared with the rule.
"""
import random
import unittest
from itertools import combinations, permutations, product

import curvature_rule as cr


# ---------------------------------------------------------------- complexes from scratch

class Complex:
    """Cubical complex of a vertex set.  `moves(v)` lists (direction, end).  A cube is present when
    all its corners are."""

    def __init__(self, vertices, moves):
        self.v = set(vertices)
        self.out = {v: {d: w for d, w in moves(v) if w in self.v} for v in self.v}

    def corners(self, v, dirs):
        """All corners of the cube at v in the given directions, or None."""
        cube = [v]
        for d in dirs:
            new = []
            for u in cube:
                w = self.out[u].get(d)
                if w is None:
                    return None
                new.append(w)
            cube += new
        return cube if len(set(cube)) == len(cube) else None

    def cubes(self):
        found = {0: {frozenset([v]) for v in self.v}}
        for v in self.v:
            stack = [((), list(self.out[v]))]
            while stack:
                dirs, rest = stack.pop()
                for k, d in enumerate(rest):
                    c = self.corners(v, dirs + (d,))
                    if c:
                        found.setdefault(len(dirs) + 1, set()).add(frozenset(c))
                        stack.append((dirs + (d,), rest[k + 1:]))
        return found

    def flag(self):
        """Directions that span squares in pairs span a cube, at every vertex."""
        for v in self.v:
            dirs = list(self.out[v])
            good = {frozenset(p) for p in combinations(dirs, 2) if self.corners(v, p)}
            stack = [((d,), dirs[k + 1:]) for k, d in enumerate(dirs)]
            while stack:
                s, rest = stack.pop()
                if len(s) > 2 and not self.corners(v, s):
                    return False
                for k, d in enumerate(rest):
                    if all(frozenset((d, e)) in good for e in s):
                        stack.append((s + (d,), rest[k + 1:]))
        return True

    def betti(self):
        """Components and independent loops, by ranks over the field with two elements."""
        c = self.cubes()
        v = {x: 1 << k for k, x in enumerate(self.v)}
        e = {x: 1 << k for k, x in enumerate(c.get(1, ()))}
        d1 = rank([sum(v[y] for y in x) for x in e])
        d2 = []
        for s in c.get(2, ()):
            d2.append(sum(e[frozenset(p)] for p in combinations(s, 2) if frozenset(p) in e))
        return len(v) - d1, len(e) - d1 - rank(d2)

    def graph_after_collapse(self):
        """Remove free faces.  Returns the remaining cubes of dimension two and more and the edges."""
        cells = {x: k for k, s in self.cubes().items() for x in s}
        over = {x: set() for x in cells}
        for x, k in cells.items():
            for y, m in cells.items():
                if m == k - 1 and y < x:
                    over[y].add(x)
        todo = [x for x in cells if len(over[x]) == 1]
        while todo:
            x = todo.pop()
            if x not in cells or len(over[x]) != 1 or cells[x] == 0:
                continue
            y = next(iter(over[x]))
            if over[y]:
                continue
            for z in (x, y):
                k = cells.pop(z)
                for w, m in cells.items():
                    if m == k - 1 and z in over[w]:
                        over[w].discard(z)
                        todo.append(w)
        return [x for x, k in cells.items() if k > 1], [x for x, k in cells.items() if k == 1]


def rank(rows):
    lead = {}
    for r in rows:
        while r:
            b = r.bit_length()
            if b not in lead:
                lead[b] = r
                break
            r ^= lead[b]
    return len(lead)


def rule_complex(n, rule):
    return Complex(rule, lambda v: [(i, v ^ 1 << i) for i in range(n)])


def poses(m):
    """All poses without a collision, by adding one part after the other."""
    found = [()]
    for k, p in enumerate(m.parts):
        tests = [(a, ok) for (a, b), ok in m.allowed.items() if b == k]
        found = [q + (x,) for q in found for x in p['positions']
                 if all((q[a], x) in ok for a, ok in tests)]
    return found


def machine_complex(m):
    """Directions are (part, step of its track), so a cube moves different parts."""
    ways = []
    for p in m.parts:
        w = {x: [] for x in p['positions']}
        for e, (a, b) in enumerate(p['track']):
            w[a].append((e, b))
            w[b].append((e, a))
        ways.append(w)
    return Complex(poses(m), lambda q: [((k, e), q[:k] + (y,) + q[k + 1:])
                                        for k, x in enumerate(q) for e, y in ways[k][x]])


def check_exact(test, m, rule):
    """Readings, connected hidden poses over every setting, every allowed change."""
    c = machine_complex(m)
    shown = [(k, p['switch'], p['shows']) for k, p in enumerate(m.parts) if p['switch'] is not None]

    def read(q):
        return sum(bits[q[k]] << i for k, i, bits in shown)
    over = {}
    for q in c.v:
        over.setdefault(read(q), set()).add(q)
    test.assertEqual(set(over), set(rule))
    visible = {k for k, _, _ in shown}
    for v, qs in over.items():
        start = next(iter(qs))
        reached = cr.flood(start, lambda q: [w for (k, _), w in c.out[q].items()
                                             if k not in visible or read(w) == v])
        test.assertEqual(reached, qs)
        seen = {read(w) for q in qs for w in c.out[q].values()} - {v}
        bits = {b for _, b, _ in shown}
        test.assertEqual(seen, {v ^ 1 << i for i in bits if v ^ 1 << i in rule})
    return c


def classes(n):
    """One rule from each class under reordering and reversing the switches."""
    size = 1 << n
    maps = []
    for p in permutations(range(n)):
        for f in range(size):
            maps.append([sum((v >> i & 1) << p[i] for i in range(n)) ^ f for v in range(size)])
    seen = bytearray(1 << size)
    for code in range(1, 1 << size):
        if not seen[code]:
            rule = [v for v in range(size) if code >> v & 1]
            for m in maps:
                seen[sum(1 << m[v] for v in rule)] = 1
            yield rule


def random_rule(n, rng):
    """A random rule without a Borromean corner, found by repairing corners."""
    while True:
        rule = {v for v in range(1 << n) if rng.random() < rng.choice((.2, .35, .5))}
        for _ in range(60):
            c = cr.corner(n, rule)
            if c is None:
                break
            v, (i, j, k) = c
            rule.discard(v ^ rng.choice((0, 1 << i, 1 << j ^ 1 << k)))
        else:
            continue
        if rule:
            return rule


SMALL = [(n, r) for n in (1, 2, 3, 4) for r in classes(n)]


class Corners(unittest.TestCase):
    def test_corner_means_positive_curvature(self):
        rng = random.Random(1)
        more = [(n, {v for v in range(1 << n) if rng.random() < .6}) for n in (5, 6) for _ in range(60)]
        more += [(n, random_rule(n, rng)) for n in (5, 6) for _ in range(40)]
        for n, rule in SMALL + more:
            self.assertEqual(cr.corner(n, rule) is None, rule_complex(n, rule).flag())

    def test_small_rules_have_no_mixed_walls(self):
        """Through four switches no two walls cross in one place and touch in another."""
        count = 0
        for n, rule in SMALL:
            if cr.corner(n, rule) is None:
                count += n == 4
                self.assertFalse(mixed_walls(n, rule))
        self.assertEqual(count, 330)


def mixed_walls(n, rule):
    rule, name = set(rule), {}
    for i in range(n):
        for h, w in enumerate(cr.walls(n, rule, i)):
            for v in w:
                name[v, i] = (i, h)
    cross, touch = set(), set()
    for v in rule:
        for i, j in combinations([i for i in range(n) if (v, i) in name], 2):
            (cross if v ^ 1 << i ^ 1 << j in rule else touch).add((name[v, i], name[v, j]))
    return cross & touch


class TreeMachines(unittest.TestCase):
    def check(self, n, rule):
        x = rule_complex(n, rule)
        b = x.betti()
        self.assertEqual(b[1], 0)
        kappa = b[0]
        cubes = x.cubes()
        full = cr.tree_machine(n, rule)
        w = [len(cr.walls(n, rule, i)) for i in range(n)]
        self.assertEqual(sum(len(p['positions']) for p in full.parts),
                         2 * n + sum(2 * k + kappa for k in w))
        machines = [full]
        if kappa == 1:
            machines.append(cr.tree_machine(n, rule, short=True))
            self.assertEqual(len(machines[1].parts), n + sum(k > 1 for k in w))
        for m in machines:
            c = check_exact(self, m, rule)
            self.assertTrue(c.flag())
            self.assertEqual(c.betti(), (kappa, 0))
        self.assertEqual(len(poses(full)), sum(len(s) << d for d, s in cubes.items()))
        if kappa == 1:
            self.check_bars(n, rule, cubes)

    def check_bars(self, n, rule, cubes):
        """One forbidden combination for each pair of disjoint walls, and the poses are the rule."""
        bars, studs = cr.wall_bars(n, rule)
        self.assertEqual(len({(a, b) for a, _, b, _ in studs}), len(studs))
        if len(bars) > 11:
            return
        good = [q for q in product((0, 1), repeat=len(bars))
                if not any(q[a] == x and q[b] == y for a, x, b, y in studs)]
        c = Complex(good, lambda q: [(k, q[:k] + (1 - q[k],) + q[k + 1:]) for k in range(len(q))])
        self.assertEqual({d: len(s) for d, s in c.cubes().items()},
                         {d: len(s) for d, s in cubes.items()})
        self.assertEqual({setting(min(rule), bars, q) for q in good}, set(rule))

    def test_all_small_rules(self):
        count = 0
        for n, rule in SMALL:
            if cr.corner(n, rule) is None and cr.median_pieces(n, rule):
                self.check(n, rule)
                count += n == 4
        self.assertGreater(count, 200)

    def test_median_means_no_loop(self):
        for n, rule in SMALL:
            if cr.corner(n, rule) is None:
                self.assertEqual(cr.median_pieces(n, rule), rule_complex(n, rule).betti()[1] == 0)

    def test_larger_rules(self):
        rng, done = random.Random(3), 0
        while done < 12:
            n = rng.choice((5, 6))
            rule = random_rule(n, rng)
            rule = max(cr.pieces(rule, cr.steps(n, rule)), key=len)
            if 6 <= len(rule) <= 26 and cr.median_pieces(n, rule):
                self.check(n, rule)
                done += 1


def setting(start, bars, q):
    """What the switches show when the bars stand at q and all bars at 0 show the start."""
    for k, (i, _) in enumerate(bars):
        if q[k]:
            start ^= 1 << i
    return start


class FiveSwitches(unittest.TestCase):
    def test_touching_walls_can_be_repaired(self):
        rule = cr.five()
        self.assertEqual(len(rule), 15)
        self.assertIsNone(cr.corner(5, rule))
        self.assertEqual(mixed_walls(5, rule), {((0, 0), (1, 0))})
        m = cr.ring_machine()
        c = check_exact(self, m, rule)
        self.assertTrue(c.flag())
        x = rule_complex(5, rule)
        self.assertEqual((c.betti(), x.betti()), ((1, 1), (1, 1)))
        for y in (c, x):
            self.assertEqual(y.graph_after_collapse()[0], [])


class SevenSwitches(unittest.TestCase):
    def setUp(self):
        self.rule = cr.seven()
        self.x = rule_complex(7, self.rule)

    def test_shape(self):
        self.assertEqual(len(self.rule), 38)
        self.assertIsNone(cr.corner(7, self.rule))
        self.assertTrue(self.x.flag())
        self.assertEqual(self.x.betti(), (1, 1))
        high, edges = self.x.graph_after_collapse()
        self.assertEqual(high, [])

    def height(self, v, w):
        """+1 when switch 3 goes on at the bridge setting with only switch 0 on, whatever the gates."""
        if v & 31 == 1 and w & 31 == 9:
            return 1
        return -1 if v & 31 == 9 and w & 31 == 1 else 0

    def test_double_crossing(self):
        # the height adds up to zero around every square and to one around some loop
        for v in self.rule:
            for a, b in combinations([1 << i for i in range(7)], 2):
                q = [v, v ^ a, v ^ a ^ b, v ^ b]
                if set(q) <= self.rule:
                    self.assertEqual(sum(self.height(q[k], q[(k + 1) % 4]) for k in range(4)), 0)
        loop = cr.BRIDGE + [14, 30, 22, 20]
        self.assertTrue(all(bin(a ^ b).count('1') == 1 for a, b in zip(loop, loop[1:])))
        self.assertEqual(sum(self.height(a, b) for a, b in zip(loop, loop[1:])), 1)

        # walls of the two gates in the cover whose points are (setting, height)
        def wall(bit, v, level):
            def near(p):
                v, h = p
                for i in range(7):
                    w = v ^ 1 << i
                    if 1 << i != bit and w in self.rule and w ^ bit in self.rule:
                        yield w, h + self.height(v, w)
            return cr.flood((v, level), near)
        x0 = {(v & ~32, h) for v, h in wall(32, 6, 0)}
        self.assertEqual(len([p for p in x0 if not p[0] & 64]), 11)
        met, crossed = set(), set()
        for level in range(-5, 6):
            y = {(v & ~64, h) for v, h in wall(64, 6, level)}
            common = {p for p in x0 & y if not p[0] & 96}
            if common:
                met.add(level)
            if any(v | 96 in self.rule for v, _ in common):
                crossed.add(level)
        self.assertEqual(len(met), 3)
        low, middle, high = sorted(met)
        self.assertEqual((middle - low, high - middle), (1, 1))
        self.assertEqual(crossed, {low, high})

    def test_gates_touch_on_the_whole_bridge(self):
        for v in cr.BRIDGE:
            self.assertTrue({v, v | 32, v | 64} <= self.rule and v | 96 not in self.rule)


class TwoGates(unittest.TestCase):
    def test_four_switches_are_too_few_for_the_base(self):
        loops = 0
        for n, rule in SMALL:
            if n == 4 and cr.corner(n, rule) is None and len(cr.pieces(rule, cr.steps(n, rule))) == 1:
                loops += rule_complex(n, rule).betti()[1] > 0
                self.assertIsNone(cr.two_gates(n, rule))
        self.assertEqual(loops, 42)

    def test_five_are_enough(self):
        base = {v for v in cr.seven() if v < 32}
        s, t, a, b = cr.two_gates(5, base)
        self.assertEqual({s, t}, {frozenset(cr.GATE_X), frozenset(cr.GATE_Y)})
        self.assertEqual({a, b}, {frozenset([6]), frozenset([24])})


if __name__ == '__main__':
    unittest.main()
