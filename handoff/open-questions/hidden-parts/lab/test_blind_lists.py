import os
import random
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blind_lists as B


class BlindLists(unittest.TestCase):
    def boxes(self, n, count, pushes=2, seed=1):
        rng = random.Random(seed)
        while count:
            p = [B.random_push(n, rng) for _ in range(pushes)]
            t = B.box(n, p)
            if B.connected(t):
                count -= 1
                yield p, t

    def test_pairs_wheel_and_shares(self):
        for n in (4, 5, 6):
            for p, t in self.boxes(n, 400, seed=n):
                word = B.blind_list(t)
                self.assertEqual(word is not None, B.solvable(t))
                k = B.group_size(t)
                self.assertEqual(n % k, 0)
                self.assertEqual(k == n, word is not None)
                one = len(set(B.wheel(t))) == 1
                if word is not None:
                    self.assertTrue(one)
                    self.assertLessEqual(len(word), (n - 1) * (n - 2) + 1)
                    self.assertLessEqual(B.worst(t)[1], (n - 1) ** 2)
                else:
                    self.assertTrue(B.covering(t))
                if all(len(B.bumps(m)) <= 1 for q in p for m in B.both(q)):
                    self.assertEqual(one, word is not None)
                if n == 5 and any(B.bumps(q) for q in p):
                    self.assertIsNotNone(word)

    def test_cut_one_cycle(self):
        # A turning puzzle with one way closed is solved blind exactly when no block system keeps the
        # cut cycle inside one block.
        rng = random.Random(3)
        for n in (4, 6, 8):
            for _ in range(150):
                a, b = ({s: t for s, t in enumerate(rng.sample(range(n), n))} for _ in range(2))
                whole = B.box(n, [a, b])
                p = rng.randrange(n)
                if not B.connected(whole) or a[p] == p:
                    continue
                cycle, x = [p], a[p]
                while x != p:
                    cycle.append(x)
                    x = a[x]
                block = B.classes(whole, [(p, x) for x in cycle])
                cut = {s: t for s, t in a.items() if s != p}
                self.assertEqual(B.solvable(B.box(n, [cut, b])), len(set(block)) == 1)
                # one stop on every push, all at one state, is always enough
                if b[p] != p:
                    cut2 = {s: t for s, t in b.items() if s != p}
                    self.assertTrue(B.solvable(B.box(n, [cut, cut2])))

    def test_second_stop_spoils(self):
        knob = {2: 3, 3: 2}
        self.assertTrue(B.solvable(B.box(4, [{0: 2, 1: 3, 2: 0}, knob])))
        two = B.box(4, [{0: 2, 1: 3}, knob])
        self.assertFalse(B.solvable(two))
        self.assertEqual(len(set(B.wheel(two))), 1)

    def test_row_of_swaps(self):
        for n in (5, 7, 9):
            self.assertEqual(B.worst(B.swap_row(n))[0], (n * n - 3) // 2)

    def test_hardness_box(self):
        rng = random.Random(5)
        seen = set()
        for _ in range(60):
            length = rng.choice((3, 4))
            inner = range(1, length - 1)
            rules = []
            for _ in range(rng.randint(1, 3)):
                j = rng.choice(inner)
                others = [i for i in range(length) if i != j]
                rules.append((j, {i: rng.random() < .5 if 0 < i < length - 1 else i == 0
                                  for i in rng.sample(others, rng.randint(0, len(others)))}))
            a, b = ([True] + [rng.random() < .5 for _ in inner] + [False] for _ in range(2))
            tables, starts, goal = B.switches_box(length, rules, b)
            self.assertTrue(B.connected(tables))
            way = B.switch_path(rules, a, b)
            word = B.blind_list(tables, starts(a), goal)
            self.assertEqual(way is None, word is None)
            seen.add(way is None)
            if word is not None:
                self.assertEqual({B.run(tables, word, s) for s in starts(a)}, {goal})
                self.assertGreaterEqual(len(word), way)
        self.assertEqual(seen, {True, False})


if __name__ == "__main__":
    unittest.main()
