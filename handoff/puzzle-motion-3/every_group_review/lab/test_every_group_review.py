import itertools
import math
import sys
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import every_group_review as r


def from_cycles(n, *cycles):
    """Cycles on 1, ..., n as a tuple on 0, ..., n-1."""
    p = list(range(n))
    for c in cycles:
        for a, b in zip(c, c[1:]+c[:1]):
            p[a-1] = b-1
    return tuple(p)


def closure(gens):
    items = [tuple(range(len(gens[0])))]
    for p in items:
        for g in gens:
            q = r.compose(p, g)
            if q not in items:
                items.append(q)
    return items


GROUPS = {
    "C2": r.cyclic(2), "C3": r.cyclic(3), "C4": r.cyclic(4), "V4": [[a ^ b for b in range(4)] for a in range(4)],
    "C5": r.cyclic(5), "C6": r.cyclic(6), "S3": r.table_of(r.S3), "Q8": r.TABLES[2][4],
    "D4": r.table_of(closure([(1, 2, 3, 0), (3, 2, 1, 0)])),
}


class Links(unittest.TestCase):
    def test_lengths_of_the_note(self):
        for name in ("C2", "C3", "C4", "V4", "C5", "S3"):
            n = len(GROUPS[name])
            t = [0]+[4*3**i for i in range(n-1)]
            self.assertTrue(r.link_test(GROUPS[name], t, 2*t[-1]+4), name)

    def test_short_lengths(self):
        rulers = {2: [0, 4], 3: [0, 4, 6], 4: [0, 4, 9, 11], 5: [0, 4, 10, 12, 17], 6: [0, 4, 10, 18, 23, 25],
                  8: [0, 5, 12, 25, 27, 35, 41, 44]}
        for name, table in GROUPS.items():
            t = rulers[len(table)]
            self.assertTrue(r.good_lengths(t))
            self.assertTrue(r.link_test(table, t), name)
            self.assertTrue(r.link_test(table, t[:1]+t[:0:-1]), name)

    def test_condition_is_exact(self):
        """The condition on the lengths holds exactly when the links pass."""
        seen = [0, 0]
        for name, top in (("C2", 14), ("C3", 14), ("C4", 11), ("V4", 11)):
            n = len(GROUPS[name])
            for rest in itertools.combinations(range(1, top), n-1):
                t = [0, *rest]
                good = r.good_lengths(t)
                self.assertEqual(r.link_test(GROUPS[name], t), good, (name, t))
                seen[good] += 1
        self.assertGreater(min(seen), 20)

    def test_shortest_lists(self):
        for n, top in ((2, 4), (3, 6), (4, 11), (5, 17), (6, 25)):
            for last in range(1, top+1):
                found = any(r.good_lengths([0, *c, last]) for c in itertools.combinations(range(1, last), n-2))
                self.assertEqual(found, last == top)

    def test_lists_below_four_n_squared(self):
        for q in (2, 4, 8, 16, 32):
            points, v = r.difference_set(q)
            self.assertEqual(sorted((a-b) % v for a in points for b in points if a != b), list(range(1, v)))
        for n in range(2, 33):
            t = r.short_list(n)
            self.assertEqual(len(t), n)
            self.assertTrue(r.good_lengths(t))
            self.assertLess(max(t), 4*n*n)


class Tables(unittest.TestCase):
    def test_complete_tables(self):
        for name, x, y, t, table in r.TABLES:
            self.assertTrue(r.is_table(x, y, t, table), name)
            self.assertFalse(r.is_table(x, y, t[:-1]+[1], table), name)      # length 1 returns the identity
        _, x, y, t, table = r.TABLES[1]
        self.assertFalse(r.is_table(x, y, [0, 4, 3, 2, 5, 6], table))         # a swap and a turn exchanged

    def test_five_slots_for_s3(self):
        x, y, t = (0, 1, 3, 4, 2), (1, 2, 3, 4, 0), [0, 3, 5, 8, 10, 13]
        answers = [r.run(x, y, k) for k in t]
        self.assertEqual(set(closure(answers)), set(answers))
        self.assertEqual(len(set(answers)), 6)
        self.assertTrue(any(r.compose(a, b) != r.compose(b, a) for a in answers for b in answers))

    def test_least_slots(self):
        """Complete search on at most five slots: two swaps generate S3 or D5, and both need all five."""
        def types(n):
            out, one = set(), tuple(range(n))
            for cut in range(1, 2**n, 2):                         # one X for each way to cut 0, ..., n-1 into runs
                starts = [i for i in range(n) if cut >> i & 1]+[n]
                if sorted(b-a for a, b in zip(starts, starts[1:])) != [b-a for a, b in zip(starts, starts[1:])]:
                    continue
                x = from_cycles(n, *[tuple(range(a+1, b+1)) for a, b in zip(starts, starts[1:])])
                for y in itertools.permutations(range(n)):
                    z, a, b, c, seen = r.inverse(r.compose(x, y)), one, one, one, set()
                    for t in range(60):                           # the three orders divide 60
                        seen.add(r.compose(r.compose(a, b), c))
                        a, b, c = r.compose(a, x), r.compose(b, y), r.compose(c, z)
                    swaps = [p for p in seen if p != one and r.compose(p, p) == one]
                    for p, q in itertools.combinations(swaps, 2):
                        if r.compose(p, q) in seen and r.compose(p, q) != r.compose(q, p):
                            group, size = [one], 0
                            while size < len(group) <= 60 and seen.issuperset(group):
                                size = len(group)
                                group += {r.compose(u, v) for u in group for v in (p, q)}.difference(group)
                            if size == len(group):
                                out.add(size)
            return out
        self.assertEqual([types(n) for n in (3, 4, 5)], [set(), set(), {6, 10}])

    def test_listed_least_tables(self):
        orders = {"S3": {2: 3, 3: 2}, "D5": {2: 5, 5: 4}, "D4": {2: 5, 4: 2}, "Q8": {2: 1, 4: 6}, "A4": {2: 3, 3: 8},
                  "D6": {2: 7, 3: 2, 6: 2}, "Dic3": {2: 1, 3: 2, 4: 6, 6: 2}, "C7:C3": {3: 14, 7: 6}, "D7": {2: 7, 7: 6},
                  "D9": {2: 9, 3: 2, 9: 6}, "D10": {2: 11, 5: 4, 10: 4}, "C5:C4": {2: 5, 4: 10, 5: 4},
                  "C2^2:C4": {2: 7, 4: 8}, "C3xD5": {2: 5, 3: 2, 5: 4, 6: 10, 15: 8}}
        bound = r.landau(27)
        for name, n, order, x, y, t in r.LEAST:
            x, y = r.from_cycles(n, x), r.from_cycles(n, y)
            answers = [r.run(x, y, int(a)) for a in t.split()]
            self.assertEqual(len(set(answers)), order, name)
            self.assertTrue({r.compose(a, b) for a in answers for b in answers} == set(answers), name)
            count, one = {}, tuple(range(n))
            for a in answers:
                p, k = a, 1
                while p != one:
                    p, k = r.compose(p, a), k+1
                count[k] = count.get(k, 0)+1
            self.assertEqual(count, {1: 1, **orders[name]}, name)
            self.assertLess(order, bound[3*n])

    def test_landau(self):
        self.assertEqual(r.landau(12), [1, 1, 2, 3, 4, 6, 6, 12, 15, 20, 30, 30, 60])
        g = r.landau(400)
        self.assertTrue(all(math.log(g[m]) <= 1.05314*math.sqrt(m*math.log(m)) for m in range(2, 401)))

    def test_quaternion_table(self):
        """i, j, k are read at 2, 3, 5, adding 6 changes the sign, and every length returns a unit."""
        _, x, y, t, table = r.TABLES[2]
        self.assertTrue(r.is_table(x, y, t, table))
        one, minus = tuple(range(8)), (1, 0, 5, 6, 7, 2, 3, 4)
        i, j, k = (r.run(x, y, a) for a in (2, 3, 5))
        self.assertEqual(r.compose(i, j), k)
        for p in (i, j, k, r.compose(r.compose(i, j), k)):
            self.assertEqual(r.compose(p, p) if p != minus else p, minus)
        self.assertEqual(r.run(x, y, 12), one)
        for a in range(24):
            self.assertEqual(r.run(x, y, a+6), r.compose(minus, r.run(x, y, a)))
            self.assertIn(r.run(x, y, a), [r.run(x, y, b) for b in t])
        self.assertEqual(len(closure([x, y])), 24)

    def test_c3_at_the_lengths_of_the_note(self):
        x, y = r.affine_c3()
        self.assertEqual(len(x), 27)
        self.assertTrue(r.is_table(x, y, [0, 4, 12], r.cyclic(3)))

    def test_q8_on_48_slots(self):
        """The table of the earlier note on tables in one pass, checked against the definition."""
        slots = [(a, b) for a in range(7) for b in range(7) if (a, b) != (0, 0)]
        place = {s: i for i, s in enumerate(slots)}
        act = lambda m: tuple(place[(m[0]*a+m[1]*b) % 7, (m[2]*a+m[3]*b) % 7] for a, b in slots)
        y, z = act((1, 1-3, 0, 1)), act((0, -1, 1, 3))
        x = r.inverse(r.compose(y, z))
        t = [0, 32, 43, 74, 84, 116, 127, 158]
        answers = [r.run(x, y, k) for k in t]
        self.assertEqual(len(set(answers)), 8)
        self.assertEqual(set(closure(answers)), set(answers))
        one = answers[0]
        self.assertEqual(sum(a != one and r.compose(a, a) == one for a in answers), 1)


class Quotients(unittest.TestCase):
    """Finite quotients of the infinite group itself in which the answers stay alive."""

    def test_c2(self):
        x, y = r.TABLES[0][1:3]
        self.assertTrue(r.is_quotient(x, y, [(0, 1, 2, 3), y], [0, 4], r.cyclic(2)))

    def test_c3(self):
        x = from_cycles(9, (3, 6, 9))
        y = from_cycles(9, (3, 8, 5, 9, 7, 4, 6, 2, 1))
        h = from_cycles(9, (5, 4, 1), (8, 7, 2), (9, 6, 3))
        marks = [tuple(range(9)), h, r.compose(h, h)]
        self.assertTrue(r.is_quotient(x, y, marks, [0, 4, 6], r.cyclic(3)))
        self.assertTrue(r.is_table(x, y, [0, 4, 6], r.cyclic(3)))

    def test_three_elements_of_s3(self):
        x = from_cycles(9, (3, 5, 6, 9, 8, 7, 4, 2, 1))
        y = from_cycles(9, (4, 8), (7, 9))
        a, b = from_cycles(9, (2, 3), (7, 9)), from_cycles(9, (3, 6), (7, 9))
        self.assertEqual(len(closure([a, b])), 6)
        for p in (a, b):
            self.assertEqual(r.compose(y, p), r.compose(p, y))
        for t, g in ((0, tuple(range(9))), (4, a), (6, b)):
            self.assertEqual(r.run(x, y, t), r.compose(r.compose(x, g), r.inverse(x)))
        self.assertEqual(r.run(x, y, 4), from_cycles(9, (1, 5), (4, 8)))
        self.assertEqual(r.run(x, y, 6), from_cycles(9, (5, 9), (4, 8)))


if __name__ == "__main__":
    unittest.main()
