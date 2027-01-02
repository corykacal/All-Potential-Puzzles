"""Independent checks for research/universal/planar_part.md. Run with python -B lab/test_planar_part.py"""
import os
import random
import sys
import unittest
from fractions import Fraction
from itertools import combinations, permutations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import planar_part as pp


def rank_mod(rows, p):
    rows, rank = [[v % p for v in r] for r in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        k = next((k for k in range(rank, len(rows)) if rows[k][c]), None)
        if k is None:
            continue
        rows[rank], rows[k] = rows[k], rows[rank]
        inv = pow(rows[rank][c], -1, p)
        for j in range(len(rows)):
            if j != rank and rows[j][c]:
                f = rows[j][c] * inv
                rows[j] = [(a - f * b) % p for a, b in zip(rows[j], rows[rank])]
        rank += 1
    return rank


def homs(generators, relators, degree):
    """Number of homomorphisms of a presented group to the symmetric group."""
    group = list(permutations(range(degree)))
    inverse = {g: tuple(sorted(range(degree), key=g.__getitem__)) for g in group}
    count = 0
    for images in product(group, repeat=generators):
        good = True
        for w in relators:
            for start in range(degree):
                k = start
                for a in w:
                    k = (images[a - 1] if a > 0 else inverse[images[-a - 1]])[k]
                if k != start:
                    good = False
                    break
            if not good:
                break
        count += good
    return count


class Fibres(unittest.TestCase):
    """The finite list of cases in the proof, for each controller and with no plan at all."""

    def test_every_type(self):
        for make in pp.CONTROLLERS.values():
            controller = make()
            for hall, state in product((True, False), product(("out", "in", "on"), repeat=3)):
                if not hall and "on" in state:
                    continue
                true = {"hall"} if hall else set()
                for a, s in zip(pp.ARMS, state):
                    true |= {("in", a)} if s != "out" else set()
                    true |= {("on", a)} if s == "on" else set()
                legal = {c for c, need in controller.need.items() if need <= true}
                cells = {d: [c for c in family if all(v in legal for v in controller.corners(c))]
                         for d, family in controller.cells.items()}
                near = {c: set() for c in legal}
                for e in cells[1]:
                    a, b = controller.corners(e)
                    near[a].add(b)
                    near[b].add(a)
                part = {}
                for c in legal:
                    if c not in part:
                        part[c], stack = c, [c]
                        while stack:
                            for q in near[stack.pop()]:
                                if q not in part:
                                    part[q] = c
                                    stack.append(q)
                expected = [controller.ends[a] for a in pp.ARMS if state[a] == "in"]
                if hall:
                    expected.append(controller.home)
                self.assertEqual(len({part[c] for c in expected}), len(expected))
                self.assertEqual(len(set(part.values())), len(expected))
                for a in pp.ARMS:
                    if state[a] == "on":
                        self.assertEqual(part[controller.ends[a]], part[controller.home])
                # every piece shrinks to a point: remove free faces until only points are left
                alive = {c for family in cells.values() for c in family}
                faces = {c: [f for _, f in controller.boundary(c)] for c in alive}
                over = {c: set() for c in alive}
                for c in alive:
                    for f in faces[c]:
                        over[f].add(c)
                work = [c for c in alive if len(over[c]) == 1]
                while work:
                    c = work.pop()
                    if c not in alive or len(over[c]) != 1:
                        continue
                    top = next(iter(over[c]))
                    if over[top]:
                        continue
                    for gone in (top, c):
                        alive.discard(gone)
                        for f in faces[gone]:
                            over[f].discard(gone)
                            work.append(f)
                self.assertEqual(len(alive), len(expected))

    def test_three_bars_need_intervals_only(self):
        for hall, state in product((True, False), product(("out", "in", "on"), repeat=3)):
            if not hall and "on" in state:
                continue
            true = {"hall"} if hall else set()
            for a, s in zip(pp.ARMS, state):
                true |= {("in", a)} if s != "out" else set()
                true |= {("on", a)} if s == "on" else set()
            for need in pp.three_bars().needs:
                free = [k for k in sorted(need) if need[k] <= true]
                self.assertEqual(free, list(range(free[0], free[-1] + 1)))


class Shapes(unittest.TestCase):
    def check(self, generators, words, controller, plan=None):
        plan = plan or pp.compile_words(generators, words)
        pp.check_plan(plan)
        m = pp.Machine(plan, controller)
        self.assertEqual(m.components(), 1)
        self.assertEqual(m.euler(), 1 - generators + len(words))
        rows = [[sum((a > 0) - (a < 0) for a in w if abs(a) == g) for g in range(1, generators + 1)]
                for w in words]
        for p in (2, 3, 5):
            r = rank_mod(rows, p) if generators and words else 0
            self.assertEqual(pp.betti(m, p), [1, generators - r, len(words) - r, 0, 0, 0])
        g, rel, read = pp.fundamental_group(m, ((0, 0), m.controller.home))
        self.assertEqual(pp.smith_torsion(rel, g), pp.smith_torsion(words, generators))
        for degree in (3, 4) if max(g, generators) <= 2 else (3,):
            self.assertEqual(homs(g, rel, degree), homs(generators, words, degree))
        return m, g, rel, read

    def test_examples(self):
        for name, (g, words) in pp.EXAMPLES.items():
            for key, make in pp.CONTROLLERS.items():
                if key != "star" and len(words) > 1:
                    continue
                with self.subTest(name=name, controller=key):
                    self.check(g, words, make())

    def test_orders(self):
        for name, order in (("sphere", 1), ("dunce hat", 1), ("projective plane", 2),
                            ("group of order six", 6)):
            g, words = pp.EXAMPLES[name]
            m = pp.Machine(pp.compile_words(g, words), pp.Star())
            n, rel, _ = pp.fundamental_group(m, ((0, 0), "home"))
            self.assertEqual(len(pp.coset_table(n, rel)), order)

    def test_generator_motions(self):
        """Each generator is the lap around the first room of its row: words die in the machine
        exactly when they die in the group of order six."""
        g, words = pp.EXAMPLES["group of order six"]
        plan = pp.compile_words(g, words)
        m = pp.Machine(plan, pp.Star())
        base = (2, 4 * (g - 1) + 5)
        n, rel, read = pp.fundamental_group(m, (base, "home"))
        ours, given = pp.coset_table(n, rel), pp.coset_table(g, words)
        image = {}
        for i in (1, 2):
            walk = [(p, "home") for p in pp.generator_walk(plan, g, i)]
            self.assertEqual(walk[0], walk[-1])
            self.assertTrue(all(p in m.poses for p in walk))
            image[i] = read(walk)
            image[-i] = [-a for a in reversed(image[i])]
        for length in range(1, 6):
            for w in product((1, -1, 2, -2), repeat=length):
                a = b = 0
                for s in w:
                    a = given[a][s]
                    for t in image[s]:
                        b = ours[b][t]
                self.assertEqual(a == 0, b == 0)

    def test_random_presentations(self):
        rng = random.Random(7)
        for _ in range(6):
            g = rng.randint(1, 2)
            words = [[rng.choice((1, -1)) * rng.randint(1, g) for _ in range(rng.randint(0, 4))]
                     for _ in range(rng.randint(0, 2))]
            self.check(g, words, pp.Star())


class Solids(unittest.TestCase):
    def test_solids_are_the_boxes(self):
        """True solids in true positions overlap exactly in the open boxes around forbidden points."""
        plan, alpha, rng = pp.three_rooms(), Fraction(3, 4), random.Random(3)
        places = pp.solid_places(plan, alpha)
        self.assertEqual(len(places), 7)
        bars = pp.three_bars()
        free = [pp.intervals(plan, b) for b in range(3)]
        size = [(0, 4), (0, 4), (-2, 2), (0, 2), (0, 3)]
        near = lambda v, k: abs(v - k) < alpha

        def blocked(pose):
            for (i, j) in free[0]:
                if near(pose[0], i) and near(pose[1], j):
                    for b in range(3):
                        if any(near(pose[2 + b], k) and k not in free[b][i, j] for k in bars.needs[b]):
                            return True
            return any(near(pose[2 + b], k) and near(pose[2 + c], l) and (k, l) not in allowed
                       for (b, c), allowed in bars.pairs.items()
                       for k in bars.needs[b] for l in bars.needs[c])

        seen = [0, 0]
        m = pp.Machine(plan, bars)
        cells = [c for d in range(1, 5) for c in m.cells[d]]
        for n in range(900):
            if n % 3 == 0:      # a random point of a random cell with legal corners
                (x, y, dx, dy), (c, moving) = rng.choice(cells)
                f = lambda: Fraction(rng.randint(0, 8), 8)
                pose = [x + dx * f(), y + dy * f()] + [k + (b in moving) * f() for b, k in enumerate(c)]
                self.assertFalse(blocked(pose))
            elif n % 3 == 1:    # close to a legal pose
                (x, y), c = rng.choice(sorted(m.poses))
                pose = [min(hi, max(lo, v + Fraction(rng.randint(-5, 5), 16)))
                        for v, (lo, hi) in zip((x, y) + c, size)]
            else:
                pose = [Fraction(rng.randint(16 * lo, 16 * hi), 16) for lo, hi in size]
            seen[blocked(pose)] += 1
            self.assertEqual(pp.collides(places, pose), blocked(pose))
        self.assertGreater(min(seen), 150)


class ThreeRooms(unittest.TestCase):
    def test_exact_projective_plane(self):
        """Every step is a side of exactly two squares and the squares at each pose form one ring."""
        m = pp.Machine(pp.three_rooms(), pp.Star())
        self.assertEqual([len(m.cells[d]) for d in range(4)], [113, 224, 112, 0])
        sides, rings = {e: 0 for e in m.cells[1]}, {p: {} for p in m.poses}
        for q in m.cells[2]:
            faces = [f for _, f in m.boundary(q)]
            for f in faces:
                sides[f] += 1
            for f, g in combinations(faces, 2):
                for p in set(m.ends(f)) & set(m.ends(g)):
                    rings[p].setdefault(f, set()).add(g)
                    rings[p].setdefault(g, set()).add(f)
        self.assertEqual(set(sides.values()), {2})
        for ring in rings.values():
            start = next(iter(ring))
            seen, stack = {start}, [start]
            while stack:
                for g in ring[stack.pop()] - seen:
                    seen.add(g)
                    stack.append(g)
            self.assertEqual(seen, set(ring))
            self.assertTrue(all(len(v) == 2 for v in ring.values()))

    def test_red_steps(self):
        """The coloring from the note: every legal square has an even number of red sides."""
        m = pp.Machine(pp.three_rooms(), pp.Star())
        rim = {((0, 0), (1, 0)), ((3, 0), (4, 0)), ((0, 3), (0, 4))}
        lines = {0: {((1, 0), (1, 1)), ((2, 0), (2, 1)), ((3, 0), (3, 1))},
                 1: {((0, 1), (1, 1)), ((0, 2), (1, 2)), ((0, 3), (1, 3))},
                 2: {((3, 1), (4, 1)), ((3, 2), (4, 2)), ((3, 3), (4, 3)),
                     ((3, 3), (3, 4)), ((2, 3), (2, 4)), ((1, 3), (1, 4))}}

        def red(edge):
            (a, c), (b, d) = m.ends(edge)
            if c != d:
                return 0
            return int((a, b) in rim or (c != "home" and c[1] == 2 and (a, b) in lines[c[0]]))
        for q in m.cells[2]:
            self.assertEqual(sum(red(f) for _, f in m.boundary(q)) % 2, 0)
        for outline, _ in (family[0] for family in m.plan.pages):
            self.assertEqual(sum(a in outline and b in outline for a, b in rim), 2)
        for room in m.plan.rooms:
            walk = pp.lap(m.plan, room)
            self.assertEqual(sum(tuple(sorted(s)) in rim for s in zip(walk, walk[1:])), 1)

    def test_laps(self):
        """One lap around a room never shrinks, two laps do, for all three controllers."""
        plan = pp.three_rooms()
        pp.check_plan(plan)
        sizes = []
        for make in pp.CONTROLLERS.values():
            m = pp.Machine(plan, make())
            sizes.append(len(m.poses))
            g, rel, read = pp.fundamental_group(m, ((0, 0), m.controller.home))
            self.assertEqual((g, pp.smith_torsion(rel, g)), (1, (0, [2])))
            self.assertEqual(pp.betti(m, 2), [1, 1, 1, 0, 0, 0])
            self.assertEqual(pp.betti(m, 3), [1, 0, 0, 0, 0, 0])
            for room in plan.rooms:
                walk = [(p, m.controller.home) for p in pp.lap(plan, room)]
                self.assertEqual(sum((a > 0) - (a < 0) for a in read(walk)) % 2, 1)
        self.assertEqual(sizes, [113, 202, 288])


if __name__ == "__main__":
    unittest.main()
