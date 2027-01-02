"""Tests of many_hands.py by listing poses and rounds directly."""

import random
import unittest
from itertools import combinations, product

if __package__:
    from . import many_hands as H
else:
    import many_hands as H


def walk(m, rng, length):
    p = tuple(rng.randrange(n) for n in m.places)
    for _ in range(50):
        if m.legal(p):
            break
        p = tuple(rng.randrange(n) for n in m.places)
    else:
        return None
    start, word = p, []
    for _ in range(length):
        steps = [(i, d) for i in range(len(p)) for d in (1, -1)
                 if m.legal(p[:i] + (p[i] + d,) + p[i + 1:])]
        if not steps:
            break
        i, d = rng.choice(steps)
        word.append((i, min(p[i], p[i] + d), d))
        p = p[:i] + (p[i] + d,) + p[i + 1:]
    return start, word, p


def stacks(m, word):
    """A name for the kind of a play, independent of the order of exchangeable steps."""
    row = H.unwind(m.free, word)
    gaps = [(i, x) for i, n in enumerate(m.places) for x in range(n - 1)]
    return tuple(tuple(a[2] if a[:2] == g else 0 for a in row
                       if a[:2] == g or not m.free(a, g + (1,))) for g in gaps)


def fewest(m, start, kind, hands, limit):
    """Fewest rounds to reach a kind, over all plays in rounds, by flooding pose and kind."""
    seen, layer = {stacks(m, [])}, [(start, [])]
    for count in range(limit + 1):
        later = []
        for p, w in layer:
            if stacks(m, w) == kind:
                return count
            for d in product((-1, 0, 1), repeat=len(p)):
                moved = [i for i, x in enumerate(d) if x]
                if not moved or len(moved) > hands:
                    continue
                if not all(m.legal(tuple(x + (d[i] if i in part else 0) for i, x in enumerate(p)))
                           for k in range(1, len(moved) + 1) for part in combinations(moved, k)):
                    continue
                v = H.unwind(m.free, w + [(i, min(p[i], p[i] + d[i]), d[i]) for i in moved])
                s = stacks(m, v)
                if s not in seen:
                    seen.add(s)
                    later.append((tuple(map(sum, zip(p, d))), v))
        layer = later
    return None


class ManyHands(unittest.TestCase):
    def test_greedy_is_quickest_of_its_kind(self):
        rng, done = random.Random(1), 0
        while done < 120:
            places = [rng.randint(2, 4) for _ in range(rng.randint(2, 3))]
            blocked = [(i, x, j, y) for i, j in combinations(range(len(places)), 2)
                       for x in range(places[i]) for y in range(places[j]) if rng.random() < .2]
            m = H.Bars(places, blocked)
            got = walk(m, rng, 8)
            if not got:
                continue
            start, word, _ = got
            row = H.unwind(m.free, word)
            rounds = H.greedy(m.free, row)
            p = start
            for r in rounds:                       # every order of every round is legal
                for k in range(1, len(r) + 1):
                    for part in combinations(r, k):
                        q = list(p)
                        for i, _, d in part:
                            q[i] += d
                        self.assertTrue(m.legal(tuple(q)))
                p = tuple(q)
            self.assertEqual(len(rounds), H.longest_chain(m.free, row))
            n, kind = len(places), stacks(m, word)
            self.assertEqual(fewest(m, start, kind, n, 8), len(rounds))
            two = fewest(m, start, kind, 2, 8)
            self.assertLessEqual(2 * two, len(row) + len(rounds))
            self.assertLessEqual(two, len(H.cut(rounds, 2)))
            done += 1

    def test_corners(self):
        rng, done = random.Random(2), 0
        while done < 150:
            n = rng.randint(2, 3)
            places = [rng.randint(2, 4) for _ in range(n)]
            contacts = []
            for _ in range(rng.randint(1, 4)):
                i, j = rng.sample(range(n), 2)
                contacts.append((i, rng.choice((1, -1)), rng.randrange(places[i]),
                                 j, rng.choice((1, -1)), rng.randrange(places[j])))
            blocked = [(i, x, j, y) for i, u, a, j, v, b in contacts
                       for x in range(places[i]) for y in range(places[j])
                       if u * x >= u * a and v * y >= v * b]
            m = H.Bars(places, blocked)
            poses = [p for p in product(*map(range, places)) if m.legal(p)]
            if len(poses) < 2:
                continue
            s, t = rng.sample(poses, 2)
            steps, before = H.corner_order(contacts, s, t)
            high = H.height(before)
            got = m.compare(s, t, n)
            self.assertEqual(got is None, high is None)
            if got is None:
                continue
            self.assertEqual(got, (len(steps), high, high))
            p, count = s, 0
            while p != t:
                p, count = H.together(m.legal, p, t), count + 1
            self.assertEqual(count, high)
            self.assertEqual(m.compare(s, t, 2)[1:], (H.least_rounds(before, 2),) * 2)
            done += 1

    def test_smallest_detour(self):
        self.assertEqual(H.DETOUR.compare((0, 0), (1, 5), 2), (6, 6, 5))
        pairs = list(product(range(3), range(3)))
        for bits in range(1 << 9):                 # two bars with three places: never
            m = H.Bars((3, 3), [(0, x, 1, y) for k, (x, y) in enumerate(pairs) if bits >> k & 1])
            for s in pairs:
                for t in pairs:
                    if s < t and m.legal(s) and m.legal(t) and sum(map(
                            lambda a, b: abs(a - b), s, t)) > 1:
                        got = m.compare(s, t, 2)
                        self.assertTrue(got is None or got[1] == got[2])

    def test_crowd(self):
        for h, k in ((2, 8), (2, 15), (3, 6)):
            m, s, t = H.crowd(h, k)
            steps, slow, fast = m.compare(s, t, h)
            self.assertEqual((steps, slow), (h * k, h * k))
            self.assertLessEqual(fast, k + 6 * h - 5)

    def test_no_order_for_all(self):
        w = H.THREE_FOUR
        self.assertEqual([H.least_rounds(w, h) for h in (2, 3, 4)], [6, 4, 3])
        self.assertEqual(H.first_rounds(w, 3), [{0, 1, 2}])
        self.assertEqual(H.first_rounds(w, 4), [{0, 1, 3, 4}])
        self.assertIsNone(H.one_order(w, {3: 4, 4: 3}))
        w = H.TWO_THREE
        self.assertEqual([H.least_rounds(w, h) for h in (2, 3)], [6, 4])
        self.assertIsNone(H.one_order(w, {2: 6, 3: 4}))
        self.assertIsNotNone(H.one_order(w, {2: 6}))

    def test_orders_are_machines(self):
        rng = random.Random(3)                     # one bar for each step, one stud for each wait
        for _ in range(12):
            n = 5
            before = [{k for k in range(j) if rng.random() < .35} for j in range(n)]
            m = H.Bars((2,) * n, [(k, 0, j, 1) for j in range(n) for k in before[j]])
            for h in (2, 3):
                want = H.least_rounds(before, h)
                self.assertEqual(m.compare((0,) * n, (1,) * n, h), (n, want, want))


if __name__ == "__main__":
    unittest.main()
