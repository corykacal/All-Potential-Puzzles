"""Check every family of physical_algorithms.py by listing all its poses."""
from itertools import permutations, product
import unittest

if __package__:
    from . import physical_algorithms as pa
else:
    import physical_algorithms as pa


def words(sliders, length):
    """Lists of steps that use the sliders 0, 1, ... and name them in order of appearance."""
    for w in product(range(sliders), repeat=length):
        if list(dict.fromkeys(w)) == list(range(len(set(w)))) and len(set(w)) > 1:
            yield w


class SlackLine(unittest.TestCase):
    def test_at_most(self):
        for n in range(2, 7):
            for k in range(1, n):
                m = pa.slack_line([1] * n, k)
                self.assertEqual(pa.faults(m, lambda s: sum(s) <= k), [])
                self.assertEqual(sorted(m.touch), [(i, i + 1) for i in range(n - 1)])

    def test_weights(self):
        for w in product(range(1, 4), repeat=4):
            for slack in range(max(w), 7):
                m = pa.slack_line(w, slack)
                rule = lambda s: sum(a * b for a, b in zip(w, s)) <= slack
                self.assertEqual(pa.faults(m, rule), [])

    def test_moves(self):
        """The shortest play between any two poses is the sum of all shifts and pulls."""
        m = pa.slack_line([1, 2, 1, 1], 3)
        poses = m.legal()
        for p in poses:
            for q in poses:
                far = sum(abs(a - b) for x, y in zip(p, q) for a, b in zip(x, y))
                self.assertEqual(m.distance(p, lambda r: r == q), far)

    def test_end_to_end(self):
        for n in range(2, 7):
            for k in range(1, n):
                m = pa.slack_line([1] * n, k)
                goal = tuple(int(i >= n - k) for i in range(n))
                self.assertEqual(m.distance(pa.first_out(n, k), lambda p: m.read(p) == goal),
                                 k * (n - k) + 2 * min(k, n - k))

    def test_counts(self):
        m = pa.slack_line([1] * 5, 5)
        least = {}
        for p in m.legal():
            s = m.read(p)
            least[s] = min(least.get(s, 9), p[-1][1])
        self.assertTrue(all(sum(s) == v for s, v in least.items()))

    def test_quorum(self):
        for n in range(1, 6):
            for k in range(1, n + 1):
                m = pa.quorum(n, k)
                self.assertEqual(pa.faults(m, lambda s: not s[-1] or n - sum(s[:-1]) >= k), [])

    def test_places(self):
        """A middle plate has 2k + 1 places, and a row cannot do with fewer."""
        m = pa.slack_line([1] * 7, 3)
        self.assertEqual(len(m.places[3]), 7)


class StraightBars(unittest.TestCase):
    def test_one_at_a_time(self):
        for n in range(2, 8):
            m = pa.one_at_a_time(n)
            m.read = lambda p: tuple(int(x[0] == 2) for x in p)
            seen = {}
            for p in m.legal():
                seen.setdefault(m.read(p), []).append(p)
            self.assertEqual(len(seen), n + 1)
            self.assertTrue(all(sum(s) <= 1 for s in seen))

    def test_no_straight_middle(self):
        self.assertFalse(any(pa.straight_middle(3).values()))


class Orders(unittest.TestCase):
    def test_orders(self):
        for sliders, length in ((2, 7), (3, 6), (4, 5)):
            for w in words(sliders, length):
                m = pa.order_lock(w)
                poses = m.legal()
                self.assertEqual(len(poses), len(w) + 1)
                at = {sum(x[0] for x in p): p for p in poses}
                self.assertEqual(len(at), len(w) + 1)
                for t, p in at.items():
                    self.assertEqual({sum(x[0] for x in q) for q in m.moves(p)},
                                     {t - 1, t + 1} & set(at))

    def test_contacts(self):
        for sliders, length in ((3, 6), (4, 5)):
            for w in words(sliders, length):
                self.assertEqual(pa.fewest_contacts(w), pa.neighbours(w))
                self.assertEqual(len(pa.order_lock(w).touch), pa.neighbours(w))

    def test_queue_and_stack(self):
        for n in range(3, 7):
            self.assertEqual(pa.neighbours(tuple(range(n)) * 2), n)
            self.assertEqual(pa.neighbours(tuple(range(n)) + tuple(reversed(range(n)))), n - 1)

    def test_partial_orders(self):
        """All partial orders on four steps and some on five, for two to four sliders."""
        for chains in ([[0, 1], [2, 3]], [[0], [1], [2, 3]], [[0], [1], [2], [3]],
                       [[0, 1], [2, 3], [4]]):
            steps = [s for c in chains for s in c]
            n = len(steps)
            own = {(c[a], c[b]) for c in chains for a in range(len(c)) for b in range(a + 1, len(c))}
            orders = set()
            some = [(a, b) for a in range(n) for b in range(n) if a != b]
            for bits in product((0, 1), repeat=len(some)) if n < 5 else ():
                r = {p for p, b in zip(some, bits) if b} | own
                if all((b, a) not in r for a, b in r) and all(
                        (a, d) in r for a, b in r for c, d in r if b == c):
                    orders.add(frozenset(r))
            if n == 5:
                for line in permutations(steps):
                    for cut in range(1, 5):
                        r = {(a, b) for a in line[:cut] for b in line[cut:]} | own
                        while True:
                            new = {(a, d) for a, b in r for c, d in r if b == c} - r
                            if not new:
                                break
                            r |= new
                        if all((b, a) not in r for a, b in r):
                            orders.add(frozenset(r))
            self.assertTrue(orders)
            for r in orders:
                cover = {(a, b) for a, b in r if not any((a, c) in r and (c, b) in r for c in steps)}
                m = pa.precedence_lock(chains, sorted(cover))
                ends = lambda p: {s for c, x in zip(chains, p) for s in c[:x[0]]}
                closed = lambda d: all(a in d for a, b in r if b in d)
                want = [p for p in product(*(range(len(c) + 1) for c in chains))
                        if closed({s for c, x in zip(chains, p) for s in c[:x]})]
                poses = m.legal()
                self.assertEqual(sorted(tuple(x[0] for x in p) for p in poses), sorted(want))
                start = tuple((0,) for _ in chains)
                self.assertEqual(m.distance(start, lambda p: len(ends(p)) == n), n)


class Conditions(unittest.TestCase):
    def test_compare(self):
        for d in range(1, 4):
            m = pa.compare_lock(d)
            self.assertEqual(len(m.places), 3 * d + 1)
            self.assertEqual(len(m.touch), 3 * d)
            self.assertEqual(pa.faults(m, pa.comparing(d)), [])

    def test_gates(self):
        """Two or three keys, all pairs of gates with two sides."""
        keys = [("key", i) for i in range(3)]
        sides = [[], keys[:1], keys[1:2], keys[1:], keys]
        for a, b in product(sides, repeat=2):
            for c, d in product(sides, repeat=2):
                gates = [[a, b], [c + [("gate", 0)], d]]
                m = pa.condition_lock(3, gates)
                ok = lambda side, s: all(s[i] for kind, i in side if kind == "key")
                rule = lambda s: not s[-1] or (ok(a, s) or ok(b, s)) and ok(c, s) or ok(d, s)
                self.assertEqual(pa.faults(m, rule), [])

    def test_needs_one_polarity(self):
        """A key that is asked for in both positions can get stuck while the bolt is out."""
        places = [[(0,), (1,)], [(1, 0), (1, 1)]]
        touch = {(0, 1): {((0,), (1, 0)), ((1,), (1, 1))}}
        m = pa.Machine(places, touch, [(0, 0)])
        self.assertEqual({kind for kind, _ in pa.faults(m, lambda s: True)},
                         {"misses the change"})


class Sorting(unittest.TestCase):
    def test_sorter(self):
        for n, top in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2)):
            m = pa.sorter(n, top)
            self.assertEqual(len(m.places), n + 2 * len(pa.NETWORKS[n]))
            self.assertEqual(len(m.touch), 4 * len(pa.NETWORKS[n]))
            rule = lambda s: all(a <= b for a, b in zip(sorted(s[:n]), s[n:]))
            self.assertEqual(pa.faults(m, rule), [])

    def test_four(self):
        for values in product((0, 1), repeat=4):
            m = pa.sorter(4, 1)
            m.places[:4] = [[(v,)] for v in values]
            least = [9] * 4
            for p in m.legal():
                least = [min(a, b) for a, b in zip(least, m.read(p)[4:])]
            self.assertEqual(least, sorted(values))


class General(unittest.TestCase):
    def test_circuits(self):
        for n in range(1, 7):
            for k in range(1, n):
                c, out = pa.counting_circuit(n, k)
                for s in product((0, 1), repeat=n):
                    self.assertEqual(c.value(out, s), int(sum(s) <= k))
        for d in range(1, 4):
            c, out = pa.comparing_circuit(d)
            for s in product((0, 1), repeat=2 * d + 1):
                self.assertEqual(c.value(out, s), int(pa.comparing(d)(s)))

    def test_rows_of_three(self):
        """Two sides of the middle plate are enough for every rule on three switches."""
        fewest = pa.rows_of_three(2)
        self.assertEqual(len(fewest), 255)
        self.assertEqual(sum(v == 1 for v in fewest.values()), 99)
        boxes = [(a, b) for a in ((), (0,), (1,), (0, 1)) for b in ((), (0,), (1,), (0, 1))]
        found = set()
        outer, middle = [(0,), (1,)], [(0, 0), (0, 1), (1, 0), (1, 1)]
        for choice in product(boxes, repeat=4):
            touch = {(0, 1): {((v,), p) for p, (a, _) in zip(middle, choice) for v in (0, 1)
                              if v not in a},
                     (1, 2): {(p, (v,)) for p, (_, b) in zip(middle, choice) for v in (0, 1)
                              if v not in b}}
            shows = frozenset((x, m[0], z) for m, (a, b) in zip(middle, choice) for x in a for z in b)
            if not shows or shows in found:
                continue
            machine = pa.Machine([outer, middle, outer], touch, [(0, 0), (1, 0), (2, 0)])
            if not pa.faults(machine, lambda s: s in shows):
                found.add(shows)
        self.assertEqual(len(found), 255)


if __name__ == "__main__":
    unittest.main()
