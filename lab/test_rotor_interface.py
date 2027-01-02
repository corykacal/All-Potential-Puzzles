"""Exact checks for research/travel/rotor_interface.md. Units are ticks of one turn."""
from collections import defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, combinations, product
from math import prod
import unittest


def center_ticks(k, stop):
    """All unwrapped center positions of one arm with the end dial at zero."""
    positions = {0}
    for _ in range(k):
        positions = {2*a + e for a in positions for e in range(-stop, stop+1)}
    return positions


@lru_cache(None)
def assembly(k, stop, ticks):
    """Join two arms at equal actual center angle. Keep all relative turn counts."""
    m = 2**k
    by_angle = defaultdict(list)
    positions = center_ticks(k, stop)
    for p in positions:
        by_angle[p % ticks].append(p)
    results = []
    for x in range(ticks):
        offsets = set()
        for p in positions:
            a = p + m*x
            for b in by_angle[a % ticks]:
                offsets.add((a-b)//ticks)
        results.append(frozenset(offsets))
    return tuple(results)


def conflicts(k, table):
    m = 2**k
    adj = [set() for _ in range(m)]
    for offsets in table:
        for a, b in combinations(offsets, 2):
            adj[a % m].add(b % m)
            adj[b % m].add(a % m)
    return adj


def colorable(adj, limit):
    """Direct search with colors named in order of first use."""
    colors = []

    def search(used):
        v = len(colors)
        if v == len(adj):
            return True
        blocked = {colors[j] for j in adj[v] if j < v}
        for c in range(min(limit, used+1)):
            if c not in blocked:
                colors.append(c)
                if search(max(used, c+1)):
                    return True
                colors.pop()
        return False

    return search(0)


def push(left):
    """Single-knob motion from rest. One turn is 120 ticks, one slot allows ±8."""
    rotors = [left]
    for _ in range(4):
        rotors.append(max(0, 2*rotors[-1]-8))
    for _ in range(3):
        rotors.append(max(0, Fraction(rotors[-1]-8, 2)))
    return rotors + [0]


def raw_profiles(left, right, ticks):
    """Compute possible residual offsets at every reading, using actual gear ratios."""
    def ends(gears):
        vals = {0}
        for gain, clearance in gears:
            vals = {gain*v + j for v in vals for j in range(-clearance, clearance+1)}
        return vals

    m = prod(a for a, _ in left)
    n = prod(a for a, _ in right)
    residuals = {b-a for a in ends(left) for b in ends(right)}
    return {(x, y): frozenset(w for w in residuals if (m*x-n*y-w) % ticks == 0)
            for x, y in product(range(ticks), repeat=2)}


def alternating_strokes(m, n):
    """Search hand and center readings, directly enforcing both quarter-turn slots."""
    # x,y are half-turn ticks at each driving collar. z is in quarters.
    start = (0, 0, 0)
    queue = deque([start])
    distance = {start: 0}
    while queue:
        state = x, y, z = queue.popleft()
        if state == (2, 0, 0):
            return distance[state]
        ex, ey = (z-2*x+2) % 4 - 2, (z-2*y+2) % 4 - 2
        for step in (-2, -1, 1, 2):
            for dx, dy in ((step, 0), (0, step)):
                for dz in range(-2, 3):
                    if abs(ex + dz - 2*dx) > 1 or abs(ey + dz - 2*dy) > 1:
                        continue
                    nxt = ((x+dx) % (2*m), (y+dy) % (2*n), (z+dz) % 4)
                    if nxt not in distance:
                        queue.append(nxt)
                        distance[nxt] = distance[state] + 1
    raise AssertionError("Unreachable target")


class RotorInterfaceTests(unittest.TestCase):
    def test_hidden_travel_profiles(self):
        for bounds, initial in [((1, 2, 2, 1), (0, 1, -1, 0, 1)),
                                ((0, 1, 1, 2), (0, 0, 1, 1, 0)),
                                ((1, 1, 1, 1), (0, 0, 0, 0, 0))]:
            r = list(accumulate(bounds, initial=0))
            final = defaultdict(list)
            for left in range(-4, 5):
                for offsets in product(*(range(-b, b+1) for b in bounds)):
                    p = tuple(accumulate(offsets, initial=left))
                    final[left, p[-1]].append(p)
            for (left, right), options in final.items():
                # Take the individual minima over all final poses. Check that
                # a single profile attains all of them simultaneously.
                clipped = tuple(max(left-t, right-r[-1]+t,
                                    min(x, left+t, right+r[-1]-t))
                                for x, t in zip(initial, r))
                self.assertIn(clipped, options)
                for i, x in enumerate(initial):
                    self.assertEqual(abs(clipped[i]-x), min(abs(p[i]-x) for p in options))
            if not any(initial):
                for a, b in product((-1, 1), repeat=2):
                    self.assertIn((2*a, a, 0, b, 2*b), final[2*a, 2*b])

    def test_one_hand_at_a_time(self):
        for h in range(2, 13):
            m, n = 2*h+1, 2*h-1
            self.assertEqual(alternating_strokes(m, n), 2*n*h+1)
            feasible = [(Fraction(abs(m*a+1), m) + abs(b), a, b)
                        for a, b in product(range(-m, m+1), repeat=2)
                        if abs(1+m*a-n*b) <= Fraction(1, 2)]
            self.assertEqual(min(feasible), (2*h-1 + Fraction(1, m), h-1, h))

    def test_hand_motion(self):
        for tick in range(17):
            rotors = push(tick)
            errors = [rotors[i+1] - 2*rotors[i] for i in range(4)]
            errors += [rotors[i-1] - 2*rotors[i] for i in range(8, 4, -1)]
            self.assertEqual(max(map(abs, errors)) <= 8, tick <= 15)
        self.assertEqual(push(15), [15, 22, 36, 64, 120, 56, 24, 8, 0])
        self.assertEqual(Fraction(sum(push(15)), 120), Fraction(23, 8))

    def test_direct_joins(self):
        for k in range(1, 5):
            m = 2**k
            for stop in range(8):
                ticks = 16
                table = assembly(k, stop, ticks)
                radius = 2*stop*(m-1)
                for x, reached in enumerate(table):
                    expected = {j for j in range(-m, 2*m+1)
                                if abs(m*x-j*ticks) <= radius}
                    self.assertEqual(reached, expected)

    def test_five_six_eight(self):
        table = assembly(4, 8, 120)
        self.assertTrue(all(table))
        self.assertEqual(table[0], set(range(-2, 3)))
        self.assertEqual(max(map(len, table)), 5)
        self.assertEqual([max(x for x in range(31) if j in table[x])
                          for j in range(-2, 3)], [0, 7, 15, 22, 30])
        # At 120 ticks the odd alignments (j+2)/16 lie between samples.
        # A grid fine enough to draw the witness can still miss tag collisions.
        coarse = conflicts(4, table)
        self.assertFalse(colorable(coarse, 4))
        self.assertTrue(colorable(coarse, 5))
        self.assertEqual(sum(map(len, coarse))//2, 56)
        adj = conflicts(4, assembly(4, 16, 240))
        self.assertEqual(sum(map(len, adj))//2, 64)
        self.assertFalse(colorable(adj, 5))
        self.assertTrue(colorable(adj, 6))
        labels = [(3*j % 16)//3 for j in range(16)]
        self.assertEqual(len(set(labels)), 6)
        self.assertTrue(all(labels[v] != labels[u] for v in range(16) for u in adj[v]))
        allowed = [d for d in range(1, 17) if 16 % d == 0 and
                   all((v-u) % d for v in range(16) for u in adj[v])]
        self.assertEqual(allowed, [8, 16])

    def test_all_wrap_updates(self):
        # Change x or y by one tick. Test signed crossing of the zero reference.
        table = assembly(4, 8, 120)
        m, d, ticks = 16, 5, 120

        def states(x, y):
            turns, diff = divmod(x-y, ticks)
            return {j + m*turns for j in table[diff]}

        for x, y in product(range(ticks), repeat=2):
            before = states(x, y)
            self.assertEqual(len({j % d for j in before}), len(before))
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                wx, u = divmod(x+dx, ticks)
                wy, v = divmod(y+dy, ticks)
                after = states(u, v)
                for j in before:
                    target = j - m*(wx-wy)
                    good = abs(m*(x+dx-y-dy) - ticks*j) <= 2*ticks
                    self.assertEqual(target in after, good)
                    if good:
                        self.assertEqual(target % d, (j-wx+wy) % d)

    def test_full_projection_loses_motion(self):
        table = assembly(4, 32, 120)
        self.assertTrue(all({j % 16 for j in row} == set(range(16)) for row in table))
        self.assertEqual(max(map(len, table)), 17)
        self.assertTrue({0, 16} <= table[60])
        self.assertNotIn(0, table[61])
        self.assertIn(16, table[61])
        self.assertIn(0, table[59])
        self.assertNotIn(16, table[59])

    def test_directional_replacement(self):
        arm_a = ((2, 3),)
        arm_b = ((2, 2), (2, 2))
        a = raw_profiles(arm_a, arm_a, 12)
        b = raw_profiles(arm_b, arm_b, 12)
        for p in a:
            self.assertTrue(a[p] and b[p])
            self.assertTrue({2*w for w in a[p]} <= b[p])
        self.assertEqual(a[0, 0], {0})
        self.assertEqual(b[0, 0], {-12, 0, 12})
        self.assertEqual(a[3, 0], {-6, 6})
        self.assertEqual(b[3, 0], {-12, 0, 12})

    def test_unlike_arm_layouts(self):
        # Different numbers of stages, identical total gains and weighted slack.
        a = raw_profiles(((2, 1), (3, 2)), ((2, 1), (2, 1)), 24)
        b = raw_profiles(((6, 4),), ((4, 4),), 24)
        self.assertEqual(a, b)


if __name__ == "__main__":
    unittest.main()
