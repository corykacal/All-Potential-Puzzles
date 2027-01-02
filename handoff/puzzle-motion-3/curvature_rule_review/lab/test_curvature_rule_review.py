"""Checks for curvature_rule_review.py.  Standard library only."""
import unittest
from itertools import combinations, permutations

import curvature_rule_review as cr


def connected(items, near):
    items = set(items)
    seen, todo = set(), [min(items)]
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo += [w for w in near(v) if w in items]
    return seen == items


class Seven(unittest.TestCase):
    def setUp(self):
        self.rule = cr.seven_switches()

    def test_size_and_blocks(self):
        self.assertEqual(len(self.rule), 38)
        self.assertEqual(len(list(cr.blocks(7, 3))), 560)
        self.assertEqual(cr.corners(self.rule, 7), [])
        # the same count by the definition, from every allowed setting
        for w in self.rule:
            for s in combinations(range(7), 3):
                near = [cr.change(w, *t) in self.rule for k in (1, 2) for t in combinations(s, k)]
                self.assertFalse(all(near) and cr.change(w, *s) not in self.rule)

    def test_places_of_the_gates(self):
        """Each gate is open on a path of eleven places, and both only at A and C."""
        for walk in (cr.ROWS, cr.COLUMNS):
            self.assertEqual(len(set(walk)), 11)
            for (i, a), (j, b) in combinations(enumerate(walk), 2):
                self.assertEqual(sum(x != y for x, y in zip(a, b)) == 1, j - i == 1)
        self.assertEqual({w[:5] for w in self.rule if w.endswith('11')}, {cr.A, cr.C})

    def test_circle(self):
        left = cr.shrink(self.rule, 7)
        points = {next(iter(c)) for c in left if len(c) == 1}
        ends = [tuple(c) for c in left if len(c) == 2]
        self.assertEqual(len(left), len(points) + len(ends))
        near = {p: [b if a == p else a for a, b in ends if p in (a, b)] for p in points}
        self.assertTrue(all(len(v) == 2 for v in near.values()))
        self.assertTrue(connected(points, near.get))

    def test_double_crossing(self):
        table = cr.around()
        self.assertEqual([w for w, _, _ in table], cr.ROWS)
        beside = {w: b for w, _, b in table}
        (first, yes), = beside[cr.A]
        (last, also), = beside[cr.C]
        self.assertTrue(yes and also)
        self.assertEqual(abs(first - last), 2)
        middle = (first + last) // 2
        for w in cr.BRIDGE:
            self.assertEqual(beside[w], [(middle, False)])
        self.assertEqual(sum(bool(b) for b in beside.values()), 9)


class Six(unittest.TestCase):
    def test_no_way_back(self):
        tried, found = cr.six_switches()
        self.assertEqual(found, [])
        self.assertLess(tried, 20)

    def test_blocks_quoted_in_the_proof(self):
        """The forced changes (b), (c), (e), (f) of Theorem 11, each from seven settings of a block."""
        cubes = [b for _, b in cr.blocks(6, 3)]
        nine = {a + b for a in ('00', '10', '11') for b in ('00', '10', '11')}
        base = {w + '00' for w in nine}
        y = {w + '01' for w in ('0000', '1000', '1100', '1111')}
        x = {w + '10' for w in ('0000', '1100', '1110', '1111')}
        start = base | x | y | {'110011'}
        self.assertIn('111111', cr.fill(start | {'001001'}, cubes))
        self.assertIn('000011', cr.fill(start | {'101110'}, cubes))
        low = {'000100', '000110', '000101'}
        self.assertIn('001001', cr.fill(start | low | {'001101'}, cubes))
        high = {'011100', '011110', '011101'}
        self.assertIn('001101', cr.fill(start | low | high | {'010100', '010110', '010101'}, cubes))

    def test_every_order_of_the_sides(self):
        """All places of the path next to the corner 1100 are excluded at once."""
        cubes = [b for _, b in cr.blocks(6, 3)]
        for w in ('0100', '1000', '1110', '1101'):
            got = cr.fill({'1100' + e for e in ('00', '10', '01', '11')} | {w + e for e in ('00', '10', '01')}, cubes)
            self.assertIn(w + '11', got)

    def test_the_board_on_seven_switches_has_a_way_back(self):
        """The same picture with the fifth switch on for the bridge is the rule on seven switches."""
        rule = cr.seven_switches()
        for w in cr.BRIDGE:
            self.assertTrue({w + '00', w + '10', w + '01'} <= rule and w + '11' not in rule)


class Five(unittest.TestCase):
    def test_walls_that_touch_and_cross(self):
        """Every class in the list is connected and has no seven-of-eight block, its Euler number is at most
        zero, and steps 0 and 1 are allowed at setting 0 while the two together are not."""
        classes, _, _ = cr.five_switches()
        self.assertEqual(len(classes), 81)
        self.assertEqual({len(c) for c in classes}, set(range(15, 21)))
        for places in classes:
            rule = {format(v, '05b')[::-1] for v in places}
            self.assertEqual(cr.corners(rule, 5), [])
            self.assertTrue({'00000', '10000', '01000'} <= rule and '11000' not in rule)
            self.assertTrue(connected(rule, lambda w: [cr.change(w, i) for i in range(5)]))
            layers = cr.cells(rule, 5)
            self.assertLess(sum((-1) ** k * len(c) for k, c in enumerate(layers)), 1)


if __name__ == '__main__':
    unittest.main()
