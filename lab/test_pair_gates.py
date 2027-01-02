#!/usr/bin/env python3
"""Independent checks for research/bars/two_fit.md, or_bars.md, idle_loop.md and three_positions.md.

The constructor only supplies lists of colliding position pairs.  Legal poses, readings, connectivity, exits, loops and the
exhaustive searches are all recomputed here.  Standard library only, deterministic.
"""
import random
import sys
import unittest
from itertools import combinations, permutations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pair_gates as pg  # noqa: E402


# ---------------------------------------------------------------- one machine, from its studs alone

def legal_poses(machine):
    """All legal poses, adding one bar at a time."""
    poses = [()]
    for j, size in enumerate(machine.sizes):
        rules = [(i, cells) for (i, k), cells in machine.studs.items() if k == j]
        poses = [p + (b,) for p in poses for b in range(size) if all((p[i], b) not in cells for i, cells in rules)]
    return poses


def reading(machine, pose):
    return tuple(int(p >= c) for p, c in zip(pose, machine.cuts))


def neighbours(pose):
    for i, a in enumerate(pose):
        yield i, pose[:i] + (a - 1,) + pose[i + 1:]
        yield i, pose[:i] + (a + 1,) + pose[i + 1:]


def faults(machine, rule):
    """Everything that breaks conditions (1) to (3) of an exact machine."""
    rule = set(rule)
    poses = legal_poses(machine)
    here = {p: reading(machine, p) for p in poses}
    bad = [("forbidden reading", v) for v in set(here.values()) - rule]
    fibres, exits = {}, set()
    for p, v in here.items():
        fibres.setdefault(v, []).append(p)
        exits.update((v, here[q]) for _, q in neighbours(p) if q in here and here[q] != v)
    for v in rule:
        fibre = fibres.get(v, [])
        if not fibre:
            bad.append(("missing reading", v))
            continue
        todo, seen = [fibre[0]], {fibre[0]}
        while todo:
            for _, q in neighbours(todo.pop()):
                if here.get(q) == v and q not in seen:
                    seen.add(q)
                    todo.append(q)
        if len(seen) != len(fibre):
            bad.append(("split reading", v))
        for i in range(len(v)):
            w = v[:i] + (1 - v[i],) + v[i + 1:]
            if w in rule and (v, w) not in exits:
                bad.append(("missing exit", v, w))
    return bad


def at_least_one(k):
    return {v for v in product((0, 1), repeat=k) if any(v)}


def borromean_corners(n, rule):
    """(three bits, the other bits' values, the forbidden corner) where seven of eight settings are allowed."""
    out = []
    for trio in combinations(range(n), 3):
        rest = [i for i in range(n) if i not in trio]
        for values in product((0, 1), repeat=n - 3):
            missing = []
            for corner in product((0, 1), repeat=3):
                v = [0] * n
                for i, x in zip(trio + tuple(rest), corner + values):
                    v[i] = x
                if tuple(v) not in rule:
                    missing.append(tuple(v))
            if len(missing) == 1:
                out.append((trio, missing[0]))
    return out


# ---------------------------------------------------------------- loops of moves

def core(poses, n):
    """Cube complex of a set of poses after greedy collapses: number of cells left in each dimension."""
    width = 2 * max((max(p) for p in poses), default=0) + 1
    steps = [width ** i for i in range(n)]
    cells = {sum(2 * a * s for a, s in zip(p, steps)): 0 for p in poses}
    layer = list(cells)
    for dim in range(1, n + 1):
        found = []
        for c in layer:
            for i, s in enumerate(steps):
                if c // s % width % 2 == 0 and c + s not in cells and c + 2 * s in cells \
                        and all(c // t % width % 2 == 0 for t in steps[i + 1:]):
                    # the cube spanned with one more direction is present when its two opposite faces are
                    if c // s % width + 2 < width + 1:
                        found.append(c + s)
        for c in found:
            cells[c] = dim
        layer = found
    def cofaces(c):
        return [c + e for s in steps if c // s % width % 2 == 0 for e in (-s, s)
                if 0 <= c // s % width + e // s < width and c + e in cells]
    todo = list(cells)
    while todo:
        c = todo.pop()
        if c in cells:
            over = cofaces(c)
            if len(over) == 1 and not cofaces(over[0]):
                d = over[0]
                faces = [d + e for s in steps if d // s % width % 2 for e in (-s, s)]
                del cells[c], cells[d]
                todo += [f for f in faces if f in cells]
                todo += [f + e for f in faces if f in cells for s in steps if f // s % width % 2 for e in (-s, s)]
    count = [0] * (n + 1)
    for d in cells.values():
        count[d] += 1
    return count


def components(poses):
    poses, number = set(poses), 0
    while poses:
        number += 1
        todo = [poses.pop()]
        while todo:
            for _, q in neighbours(todo.pop()):
                if q in poses:
                    poses.remove(q)
                    todo.append(q)
    return number


def contractible(machine, play):
    """Is a closed play contractible?  Swap neighbouring moves of different bars when the four poses are legal, and
    cancel a move with its undoing.  By the normal form of right-angled Artin groups this greedy reduction decides it."""
    poses = legal_poses(machine)
    seen_pairs = {(i, p[i], j, p[j]) for p in poses for i, j in permutations(range(len(machine.sizes)), 2)}
    word = []
    for p, q in zip(play, play[1:]):
        i = next(i for i in range(len(p)) if p[i] != q[i])
        word.append((i, min(p[i], q[i]), q[i] - p[i]))

    def commute(u, v):
        return u[0] != v[0] and all((u[0], u[1] + a, v[0], v[1] + b) in seen_pairs for a in (0, 1) for b in (0, 1))

    changed = True
    while changed:
        changed = False
        for s in range(len(word)):
            for t in range(s + 1, len(word)):
                if word[s][:2] == word[t][:2]:
                    if word[s][2] == -word[t][2]:
                        del word[t], word[s]
                        changed = True
                    break
                if not commute(word[s], word[t]):
                    break
            if changed:
                break
    return not word


def route(legal, start, goals, keep):
    """A shortest play from start to a pose in goals through poses satisfying keep."""
    back, todo = {start: None}, [start]
    for p in todo:
        if p in goals:
            out = []
            while p is not None:
                out.append(p)
                p = back[p]
            return out[::-1]
        for _, q in neighbours(p):
            if q in legal and q not in back and keep(q):
                back[q] = p
                todo.append(q)
    raise AssertionError("no route")


def tour(machine, readings):
    """A closed play whose readings go through the given cyclic list of adjacent readings."""
    legal = set(legal_poses(machine))
    def read(p):
        return reading(machine, p)
    first = next(p for p in sorted(legal) if read(p) == readings[0])
    play = [first]
    for v, w in zip(readings, readings[1:] + readings[:1]):
        doors = {p for p in legal if read(p) == v and any(q in legal and read(q) == w for _, q in neighbours(p))}
        play += route(legal, play[-1], doors, lambda q: read(q) == v)[1:]
        play.append(next(q for _, q in neighbours(play[-1]) if q in legal and read(q) == w))
    return play + route(legal, play[-1], {first}, lambda q: read(q) == readings[0])[1:]


def six_settings(trio, corner):
    """Once round the settings where exactly one or two of the three bits differ from the forbidden corner."""
    flips = [{0}, {0, 1}, {1}, {1, 2}, {2}, {2, 0}]
    return [tuple(x ^ (i in {trio[a] for a in f}) for i, x in enumerate(corner)) for f in flips]


# ---------------------------------------------------------------- exhaustive searches

def census(sizes, cuts):
    """All sets of allowed settings that some three-bar machine with these tracks realizes exactly, as 8-bit masks."""
    sx, sy, sz = sizes
    def bit(x, y, z):
        return 1 << (x * sy + y) * sz + z
    everything = list(product(range(sx), range(sy), range(sz)))
    cell = [0] * 8
    for x, y, z in everything:
        cell[4 * (x >= cuts[0]) + 2 * (y >= cuts[1]) + (z >= cuts[2])] |= bit(x, y, z)
    moves = []
    for axis, step in enumerate((sy * sz, sz, 1)):
        low = sum(bit(*p) for p in everything if p[axis] + 1 < sizes[axis])
        door = sum(bit(*p) for p in everything if p[axis] + 1 == cuts[axis])
        moves.append((step, low, low << step, door))
    boxes = {sum(1 << y * sz + z for y in ys for z in zs)
             for r in range(sy + 1) for ys in combinations(range(sy), r)
             for s in range(sz + 1) for zs in combinations(range(sz), s)}
    layers = {0: 0}
    for x in range(sx):
        layers = {m | b << x * sy * sz: 0 for m in layers for b in boxes}
    copies = [sum((m >> y * sz + z & 1) << (x * sy + y) * sz + z for x, y, z in everything) for m in range(1 << sy * sz)]
    masks = {m & r for r in copies for m in layers}
    found = set()
    for poses in masks:
        rule = 0
        for v in range(8):
            fibre = poses & cell[v]
            if fibre:
                grown = fibre & -fibre
                while True:
                    more = grown
                    for step, low, high, _ in moves:
                        more |= ((more & low) << step | (more & high) >> step) & fibre
                    if more == grown:
                        break
                    grown = more
                if grown != fibre:
                    break
                rule |= 1 << v
        else:
            if all(not (rule >> v & 1 and rule >> (v | 4 >> axis) & 1) or v & 4 >> axis
                   or (poses & cell[v] & moves[axis][3]) << moves[axis][0] & poses for v in range(8) for axis in range(3)):
                found.add(rule)
    return found


def three_bit_classes():
    settings = list(product((0, 1), repeat=3))
    least = {}
    for m in range(256):
        if m not in least:
            for p in permutations(range(3)):
                for f in settings:
                    image = sum(1 << settings.index(tuple(v[p[i]] ^ f[i] for i in range(3)))
                                for j, v in enumerate(settings) if m >> j & 1)
                    least[image] = m
    return least


def possible_without_hidden_bars(off):
    """Can 'at least one of k is on' be exact with these numbers of off positions, whatever the on parts are?

    Every pose with all bars off must contain a stud.  Branch on the studs of one such pose, with earlier choices kept free.
    Prune when, for some bar j alone on, no step-connected set of poses of the others lets each of them reach its top off position.
    Adding studs never repairs that, so the search is complete.  Returns False when nothing survives."""
    k = len(off)
    pairs = [(i, a, j, b) for i, j in combinations(range(k), 2) for a in range(off[i]) for b in range(off[j])]
    number = {pair: n for n, pair in enumerate(pairs)}
    full = [sum(1 << number[i, p[i], j, p[j]] for i, j in combinations(range(k), 2)) for p in product(*map(range, off))]
    views = []
    for j in range(k):
        others = [i for i in range(k) if i != j]
        poses = list(product(*[range(off[i]) for i in others]))
        clear = {}
        for n, (i, a, l, b) in enumerate(pairs):
            if j not in (i, l):
                u, v = others.index(i), others.index(l)
                clear[n] = sum(1 << x for x, p in enumerate(poses) if (p[u], p[v]) != (a, b))
        tops = [sum(1 << x for x, p in enumerate(poses) if p[u] == off[i] - 1) for u, i in enumerate(others)]
        moves, step = [], 1
        for u in reversed(range(k - 1)):
            low = sum(1 << x for x, p in enumerate(poses) if p[u] + 1 < off[others[u]])
            moves.append((step, low, low << step))
            step *= off[others[u]]
        views.append((clear, tops, moves, {}))

    def alive(j, mask):
        _, tops, moves, known = views[j]
        if mask not in known:
            known[mask], rest = False, mask & tops[0]
            while rest and not known[mask]:
                grown = rest & -rest
                while True:
                    more = grown
                    for step, low, high in moves:
                        more |= ((more & low) << step | (more & high) >> step) & mask
                    if more == grown:
                        break
                    grown = more
                known[mask] = all(grown & t for t in tops)
                rest &= ~grown
        return known[mask]

    def search(studs, kept, masks):
        options = None
        for need in full:
            if not need & studs:
                free = need & ~kept
                if options is None or free.bit_count() < options.bit_count():
                    options = free
                    if free.bit_count() < 2:
                        break
        if options is None:
            return True
        while options:
            bit = options & -options
            options ^= bit
            n = bit.bit_length() - 1
            after = [m & views[j][0].get(n, m) for j, m in enumerate(masks)]
            if all(alive(j, m) for j, m in enumerate(after) if m != masks[j]) and search(studs | bit, kept, after):
                return True
            kept |= bit
        return False

    start = []
    for j in range(k):
        size = 1
        for i in range(k):
            size *= off[i] if i != j else 1
        start.append((1 << size) - 1)
    return search(0, 0, start)


def partitions(total, parts, least=1):
    if parts == 1:
        if total >= least:
            yield (total,)
        return
    for first in range(least, total // parts + 1):
        for rest in partitions(total - first, parts - 1, first):
            yield (first,) + rest


# ---------------------------------------------------------------- tests

class TheCheckerItself(unittest.TestCase):
    def test_faults_are_noticed(self):
        """Hand-made broken machines: a forbidden reading, a split reading, a missing reading and a missing exit."""
        free = pg.Machine([2, 2], [1, 1], {})
        self.assertEqual(faults(free, product((0, 1), repeat=2)), [])
        self.assertIn(("forbidden reading", (0, 0)), faults(free, at_least_one(2)))
        self.assertIn(("missing reading", (0, 0)), faults(pg.Machine([2, 2], [1, 1], {(0, 1): [(0, 0)]}),
                                                          product((0, 1), repeat=2)))
        split = pg.Machine([2, 2, 3], [1, 1], {(0, 2): [(0, 1)]})
        self.assertIn(("split reading", (0, 0)), faults(split, product((0, 1), repeat=2)))
        shut = pg.Machine([3, 2], [2, 1], {(0, 1): [(1, 0)]})      # position 1 of the first bar needs the second on
        self.assertIn(("missing exit", (0, 0), (1, 0)), faults(shut, product((0, 1), repeat=2)))

    def test_cores_and_loops(self):
        """A full block shrinks to a point, a ring keeps one loop, two rings keep two, a hollow box keeps its walls."""
        def box(*sizes):
            return set(product(*map(range, sizes)))
        self.assertEqual(core(box(3, 4, 2), 3), [1, 0, 0, 0])
        ring = core(box(3, 3) - {(1, 1)}, 2)
        self.assertEqual((ring[0] - ring[1], ring[2]), (0, 0))
        two = core(box(3, 5) - {(1, 1), (1, 3)}, 2)
        self.assertEqual((two[0] - two[1], two[2]), (-1, 0))
        self.assertGreater(core(box(3, 3, 3) - {(1, 1, 1)}, 3)[2], 0)
        self.assertEqual(components(box(5, 2) - {(2, 0), (2, 1)}), 2)
        square = [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (1, 2), (0, 2), (0, 1), (0, 0)]
        self.assertTrue(contractible(pg.Machine([3, 3], [1, 1], {}), square))
        self.assertFalse(contractible(pg.Machine([3, 3], [1, 1], {(0, 1): [(1, 1)]}), square))


class ThreeBars(unittest.TestCase):
    def test_the_lock(self):
        lock = pg.arrow_chain(3)
        self.assertEqual((lock.sizes, lock.cuts, lock.stud_count()), ([2, 3, 3], [1, 2, 2], 3))
        self.assertEqual(len(legal_poses(lock)), 11)
        self.assertEqual(faults(lock, at_least_one(3)), [])
        for pair in lock.studs:
            weaker = pg.Machine(lock.sizes, lock.cuts, {k: c for k, c in lock.studs.items() if k != pair})
            self.assertTrue(faults(weaker, at_least_one(3)))

    def test_least_totals_by_complete_census(self):
        """Every three-bar machine with at most eight positions in all, up to reordering and reversing bars."""
        least, best = three_bit_classes(), {}
        self.assertEqual(len(set(least.values())), 22)
        for sizes, cuts in [((2, 2, 2), (1, 1, 1)), ((2, 2, 3), (1, 1, 1)), ((2, 2, 4), (1, 1, 1)),
                            ((2, 2, 4), (1, 1, 2)), ((2, 3, 3), (1, 1, 1))]:
            for rule in census(sizes, cuts):
                best.setdefault(least[rule], []).append(sizes)
        def find(*words):
            settings = list(product("01", repeat=3))
            return least[sum(1 << settings.index(tuple(w)) for w in words)]
        special = {
            find("001", "010", "100"): {(2, 2, 3)},
            find("001", "010", "011", "100"): {(2, 2, 3)},
            find("000", "010", "011", "100", "101"): {(2, 2, 3)},
            find("000", "011", "101", "110"): {(2, 2, 4)},
            find("000", "001", "011", "101", "110"): {(2, 2, 4), (2, 3, 3)},
            find("000", "001", "010", "011", "101", "110"): {(2, 2, 4), (2, 3, 3)},
            find("001", "010", "011", "100", "101", "110", "111"): {(2, 3, 3)},
        }
        never_alike = find("001", "010", "011", "100", "101", "110")
        for m in set(least.values()):
            shapes = best.get(m, [])
            if m == never_alike:
                self.assertEqual(shapes, [])
            elif m in special:
                total = min(map(sum, shapes))
                self.assertEqual({s for s in shapes if sum(s) == total}, special[m])
            else:
                self.assertIn((2, 2, 2), shapes)

    def test_three_bit_kit(self):
        """Tracks 1|1, 2|2, 2|2 for all 256 rules.  Idle loops appear exactly for the eight rules that forbid one setting."""
        settings = list(product((0, 1), repeat=3))
        for m in range(256):
            rule = {v for i, v in enumerate(settings) if m >> i & 1}
            kit = pg.three_bars(rule)
            self.assertEqual((kit.sizes, kit.cuts), ([2, 4, 4], [1, 2, 2]))
            self.assertEqual(faults(kit, rule), [])
            self.assert_loops(kit, 3, rule)
            if len(rule) == 7:
                self.assertEqual(kit.stud_count(), 3)
        self.assertEqual(pg.three_bars(settings[1:7]).stud_count(), 6)

    def assert_loops(self, machine, n, rule):
        """No Borromean corner: machine and rule collapse to graphs with equally many parts and loops.  Otherwise an idle loop."""
        corners = borromean_corners(n, rule)
        for trio, corner in corners:
            self.assertFalse(contractible(machine, tour(machine, six_settings(trio, corner))))
        if rule and not corners:
            poses = legal_poses(machine)
            above, below = core(poses, len(machine.sizes)), core(rule, n)
            self.assertEqual((sum(above[2:]), sum(below[2:])), (0, 0))
            self.assertEqual(components(poses), components(rule))
            self.assertEqual(above[0] - above[1], below[0] - below[1])

    def test_four_bit_kit(self):
        """Four tracks 2|2 for all 65,536 rules, through 402 classes under reordering and reversing."""
        settings = list(product((0, 1), repeat=4))
        classes, covered, forced = pg.four_bar_classes(), 0, 0
        where = [[settings.index(tuple(v[p[i]] ^ f[i] for i in range(4))) for v in settings] for p, f in pg.SYMMETRIES]
        for m in classes:
            ones = [i for i in range(16) if m >> i & 1]
            orbit = {sum(1 << w[i] for i in ones) for w in where}
            self.assertEqual(min(orbit), m)
            covered += len(orbit)
            rule = {settings[i] for i in ones}
            kit = pg.four_bars(rule)
            self.assertEqual((kit.sizes, kit.cuts), ([4] * 4, [2] * 4))
            self.assertEqual(faults(kit, rule), [])
            self.assert_loops(kit, 4, rule)
            forced += bool(borromean_corners(4, rule))
        self.assertEqual((len(classes), covered, forced), (402, 65536, 71))
        random.seed(5)
        for _ in range(60):                          # rules that are not the listed members of their classes
            rule = {v for v in settings if random.random() < random.choice((.3, .5, .8))}
            self.assertEqual(faults(pg.four_bars(rule), rule), [])


class AtLeastOne(unittest.TestCase):
    def test_families(self):
        for k in range(2, 7):
            for machine in (pg.arrow_chain(k), pg.comb(k)):
                self.assertEqual(faults(machine, at_least_one(k)), [])
                self.assertEqual((sum(machine.sizes), machine.stud_count()), (4 * k - 4, 2 * k - 3))
            self.assertLessEqual(max(pg.arrow_chain(k).sizes), 4)
            self.assertLessEqual(max(j - i for i, j in pg.arrow_chain(k).studs), 2)

    def test_press(self):
        for k in range(3, 7):
            machine = pg.press(k)
            self.assertEqual(faults(machine, at_least_one(k)), [])
            self.assertEqual(len(machine.sizes) - k, -(-2 * k // 3))
            self.assertEqual(machine.sizes[:k], [2] * k)
            self.assertLessEqual(max(machine.sizes), 6)

    def test_least_off_positions(self):
        """f(3) = 5, f(4) = 8, f(5) = 11: one position fewer is impossible for every split, and the chain reaches them."""
        for k, least in ((3, 5), (4, 8), (5, 11)):
            for off in partitions(least - 1, k):
                self.assertFalse(possible_without_hidden_bars(off), off)
            self.assertEqual(sum(pg.arrow_chain(k).cuts), least)
            self.assertTrue(possible_without_hidden_bars(sorted(pg.arrow_chain(k).cuts)))

    def test_three_positions_stop_at_four_bars(self):
        four = pg.Machine([3] * 4, [2] * 4, {(0, 2): [(0, 1)], (0, 3): [(1, 1)], (1, 2): [(0, 0), (0, 1), (1, 0)],
                                            (1, 3): [(1, 0)]})
        self.assertEqual(faults(four, at_least_one(4)), [])
        self.assertFalse(possible_without_hidden_bars((2, 2, 2, 2, 2)))

    def test_seven_bars_beat_the_chain(self):
        """23 positions in all, where the chain and the comb use 24."""
        self.assertEqual(faults(SEVEN, at_least_one(7)), [])
        self.assertEqual((sum(SEVEN.sizes), sum(SEVEN.cuts)), (23, 16))

    def test_one_turning_cam(self):
        """A hidden cam with three angles on a circle, where input i off blocks angle i.  Exact with a single hidden part."""
        for v in product((0, 1), repeat=3):
            angles = {a for a in range(3) if v[a]}   # the legal angles while the inputs read v
            self.assertEqual(bool(angles), any(v))
            for w in product((0, 1), repeat=3):
                if any(v) and sum(a != b for a, b in zip(v, w)) == 1 and any(w):
                    self.assertTrue(angles & {a for a in range(3) if w[a]})
        # two angles of a three-step circle are always neighbours, so every reading is connected


class Loops(unittest.TestCase):
    def test_lock_and_families(self):
        for machine in [pg.arrow_chain(k) for k in (3, 4, 5)] + [pg.comb(k) for k in (4, 5)] + [pg.press(k) for k in (3, 4)]:
            k = len(machine.cuts)
            for trio in combinations(range(k), 3):
                around = tour(machine, six_settings(trio, (0,) * k))
                self.assertFalse(contractible(machine, around))
                self.assertTrue(contractible(machine, around + around[-2::-1]))
        lock = pg.arrow_chain(3)
        idle = [(1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 1, 2), (1, 0, 2), (1, 0, 1), (1, 0, 0)]
        self.assertTrue(set(idle) <= set(legal_poses(lock)))
        self.assertFalse(contractible(lock, idle))
        self.assertEqual(core(legal_poses(lock), 3)[:2], [core(legal_poses(lock), 3)[0]] * 2)


    def test_the_cam_bank_without_cams(self):
        """Nine settings, four triples, no Borromean corner: one bar with five positions and three plain ones, no idle loop."""
        triples = [(1, 2, -3), (1, -2, 3), (-1, 2, 4), (-2, 3, -4)]
        rule = {v for v in product((0, 1), repeat=4) if all(any(v[abs(c) - 1] == (c > 0) for c in t) for t in triples)}
        self.assertEqual({sum(x << i for i, x in enumerate(v)) for v in rule}, {0, 3, 6, 7, 8, 9, 13, 14, 15})
        self.assertEqual(borromean_corners(4, rule), [])
        rail = pg.cam_bank_rail()
        poses = legal_poses(rail)
        self.assertEqual((sum(rail.sizes), rail.stud_count(), len(poses)), (11, 9, 12))
        self.assertEqual(faults(rail, rule), [])
        self.assertEqual(core(poses, 4), [1, 0, 0, 0, 0])
        start = (0, 0, 0, 0)
        count, far, todo = {start: 1}, {start: 0}, [start]
        for p in todo:
            for _, q in neighbours(p):
                if q in poses:
                    if q not in far:
                        far[q], count[q] = far[p] + 1, 0
                        todo.append(q)
                    if far[q] == far[p] + 1:
                        count[q] += count[p]
        goals = [p for p in poses if reading(rail, p) == (1, 1, 0, 0)]
        self.assertEqual([(p, far[p], count[p]) for p in goals], [((1, 4, 0, 0), 9, 1)])

    def test_random_closed_plays(self):
        """The reduction test against an independent one: in the lock, a closed play is trivial exactly when it winds zero
        times around the blocked line y = z = 1, because the lock collapses to a ring around it."""
        lock, turns = pg.arrow_chain(3), {(0, 0): 0, (1, 0): 1, (2, 0): 2, (2, 1): 3, (2, 2): 4, (1, 2): 5, (0, 2): 6, (0, 1): 7}
        legal, seen = set(legal_poses(lock)), set()
        random.seed(2)
        for _ in range(300):
            play = [(1, 2, 2)]
            for _ in range(random.randint(4, 30)):
                play.append(random.choice([q for _, q in neighbours(play[-1]) if q in legal]))
            play += route(legal, play[-1], {play[0]}, lambda q: True)[1:]
            wind = sum((turns[q[1:]] - turns[p[1:]] + 4) % 8 - 4 for p, q in zip(play, play[1:]))
            self.assertEqual(contractible(lock, play), wind == 0)
            seen.add(wind)
        self.assertGreater(len(seen), 2)


class AnyRule(unittest.TestCase):
    def test_clause_machines(self):
        random.seed(11)
        for _ in range(40):
            n = random.randint(3, 5)
            clauses = [[random.choice((1, -1)) * (i + 1) for i in random.sample(range(n), random.randint(1, min(n, 4)))]
                       for _ in range(random.randint(1, 3))]
            rule = {v for v in product((0, 1), repeat=n) if all(any(v[abs(c) - 1] == (c > 0) for c in cl) for cl in clauses)}
            machine = pg.clause_machine(n, clauses)
            self.assertEqual(faults(machine, rule), [])
            hidden = sum(-(-2 * len(c) // 3) for c in clauses if len(c) > 2)
            self.assertEqual(len(machine.sizes), n + hidden)
            if rule:
                again = pg.clauses_of(n, rule)
                self.assertEqual(rule, {v for v in product((0, 1), repeat=n)
                                        if all(any(v[abs(c) - 1] == (c > 0) for c in cl) for cl in again)})

    def test_constraint_logic(self):
        """Random cubic graphs: both compilers are exact for the legal orientations and keep the promised bounds."""
        random.seed(3)
        tried = 0
        while tried < 14:
            size = random.choice((2, 4, 4))
            ends = [v for v in range(size) for _ in range(3)]
            random.shuffle(ends)
            edges = list(zip(ends[::2], ends[1::2]))
            if any(u == v for u, v in edges):
                continue
            tried += 1
            at = {v: [e for e, ab in enumerate(edges) if v in ab] for v in range(size)}
            for trio in at.values():
                random.shuffle(trio)
            kind = {v: random.random() < .4 for v in at}
            ands, ors = {v: at[v] for v in at if kind[v]}, {v: at[v] for v in at if not kind[v]}
            rule = set()
            for way in product((0, 1), repeat=len(edges)):
                into = {v: [edges[e][way[e]] == v for e in at[v]] for v in at}
                if all((into[v][0] or into[v][1] and into[v][2]) if kind[v] else any(into[v]) for v in at):
                    rule.add(way)
            for machine, longest, bars in ((pg.constraint_logic(edges, ands, ors), 3, len(edges) + 2 * len(ors)),
                                           (pg.constraint_bars(edges, ands, ors), 4, len(edges))):
                self.assertEqual(faults(machine, rule), [])
                self.assertEqual(len(machine.sizes), bars)
                self.assertLessEqual(max(machine.sizes), longest)
                self.assertLessEqual(max(sum(i in pair for pair in machine.studs) for i in range(bars)), 4)
                self.assertLessEqual(max(map(len, machine.studs.values())), 2)

    def test_two_positions_are_greedy(self):
        """Random machines with two-position bars: distances equal the number of differing bars, and no helpful move is wrong."""
        random.seed(8)
        for _ in range(60):
            n = random.randint(3, 8)
            machine = pg.Machine([2] * n, [1] * n, {})
            for _ in range(random.randint(1, 2 * n)):
                i, j = random.sample(range(n), 2)
                machine.add(i, random.randint(0, 1), j, random.randint(0, 1))
            poses = legal_poses(machine)
            legal = set(poses)
            for s in random.sample(poses, min(4, len(poses))):
                far = {s: 0}
                todo = [s]
                for p in todo:
                    for _, q in neighbours(p):
                        if q in legal and q not in far:
                            far[q] = far[p] + 1
                            todo.append(q)
                for t in poses:
                    here, steps = t, 0
                    while True:                      # greedy play from t towards s, first helpful legal move
                        helpful = [q for _, q in neighbours(here) if q in legal
                                   and sum(a != b for a, b in zip(q, s)) < sum(a != b for a, b in zip(here, s))]
                        if not helpful:
                            break
                        here, steps = helpful[0], steps + 1
                    self.assertEqual(here == s, t in far)
                    if t in far:
                        self.assertEqual(far[t], steps)
                        self.assertEqual(steps, sum(a != b for a, b in zip(s, t)))

    def test_corner_contacts_keep_greedy_play(self):
        rng = random.Random(5)
        for _ in range(250):
            n, size = rng.choice(((2, 4), (3, 3), (3, 4), (4, 3)))
            corners = [(*rng.sample(range(n), 2), rng.randrange(size), rng.choice((-1, 1)), rng.randrange(size),
                        rng.choice((-1, 1))) for _ in range(rng.randint(1, 7))]
            legal = {p for p in product(range(size), repeat=n)
                     if not any((p[i] - a) * up >= 0 and (p[j] - b) * vp >= 0 for i, j, a, up, b, vp in corners)}
            def gap(p, q):
                return sum(abs(a - b) for a, b in zip(p, q))
            left = set(legal)
            while left:                                  # one connected piece at a time
                piece = [min(left)]
                left.discard(piece[0])
                for p in piece:
                    for _, q in neighbours(p):
                        if q in left:
                            left.discard(q)
                            piece.append(q)
                for s in piece[:12]:
                    for t in legal:                      # any helpful legal step, here the first one found
                        here, steps = s, 0
                        while here != t:
                            helpful = [q for _, q in neighbours(here) if q in legal and gap(q, t) < gap(here, t)]
                            if not helpful:
                                break
                            here, steps = helpful[0], steps + 1
                        self.assertEqual(here == t, t in piece)
                        if here == t:
                            self.assertEqual(steps, gap(s, t))
                self.assertEqual(core(piece, n), [1] + [0] * n)
                spans = [range(min(c), max(c) + 1) for c in zip(*piece)]
                avoided = [(i, j, a, u, b, v) for i, j in combinations(range(n), 2) for a in spans[i] for b in spans[j]
                           for u, v in product((-1, 1), repeat=2)
                           if not any((p[i] - a) * u >= 0 and (p[j] - b) * v >= 0 for p in piece)]
                self.assertEqual(set(piece), {p for p in product(*spans) if not any(
                    (p[i] - a) * u >= 0 and (p[j] - b) * v >= 0 for i, j, a, u, b, v in avoided)})


# found by a SAT search, one stud for each pair of bars that meet
SEVEN = pg.Machine([3, 3, 3, 3, 3, 4, 4], [2, 2, 2, 2, 2, 3, 3], {
    (0, 1): [(0, 0)], (0, 3): [(0, 0)], (0, 5): [(1, 1)], (0, 6): [(1, 0)], (1, 2): [(0, 0)], (1, 6): [(1, 2)],
    (2, 4): [(0, 0)], (2, 5): [(1, 2)], (3, 4): [(1, 0)], (3, 5): [(0, 0)], (3, 6): [(1, 0)], (4, 5): [(1, 0)],
    (4, 6): [(1, 1)]})

if __name__ == "__main__":
    unittest.main()
