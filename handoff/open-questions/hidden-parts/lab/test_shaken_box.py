"""Checks for shaken_box.py and for research/observation/loose_hidden_parts.md.

Run with python3 -B lab/test_shaken_box.py. Python 3.10+, standard library.
"""

from fractions import Fraction
from itertools import product
import random
import unittest

if __package__:
    from .shaken_box import *
    from .shaken_box import Box
else:
    from shaken_box import *


def starts(box):
    """The sets of states that look the same."""
    out = {}
    for s in box.states:
        out.setdefault(box.look(s), []).append(s)
    return out.values()


def distances(box):
    """Least number of pushes to the goal in the calm box."""
    dist = {s: 0 for s in box.states if box.goal(s)}
    while True:
        new = {s: 1 + min(dist[box.step(m, s)] for m in box.pushes if box.step(m, s) in dist)
               for s in box.states
               if s not in dist and any(box.step(m, s) in dist for m in box.pushes)}
        if not new:
            return dist
        step = min(new.values())
        dist.update({s: k for s, k in new.items() if k == step})


def random_loose(rng):
    """A random box whose loose parts only block. Pushes may be one-way."""
    sizes = [rng.randint(1, 3) for _ in range(rng.randint(2, 4))]
    states = [(c, i) for c, k in enumerate(sizes) for i in range(k)]
    table = {}
    for m in range(rng.randint(1, 3)):
        for c, k in enumerate(sizes):
            to = rng.randrange(len(sizes))
            works = rng.choice((0.0, 0.5, 1.0, 1.0))
            for i in range(k):
                if rng.random() < works:
                    table[m, (c, i)] = (to, rng.randrange(sizes[to]))
    eyes = [rng.randrange(2) for _ in sizes]
    return Box(states, range(3), lambda m, s: table.get((m, s)), lambda s: s[0] == 0,
               cls=lambda s: s[0], look=lambda s: "goal" if s[0] == 0 else eyes[s[0]])


def random_paired(rng, n):
    """A random box in which every push has its own reversal. State 0 is the goal."""
    table, pushes = {}, []
    for a in range(rng.randint(1, 2)):
        src, dst = list(range(n)), list(range(n))
        rng.shuffle(src), rng.shuffle(dst)
        for s, t in list(zip(src, dst))[: rng.randint(1, n)]:
            table[(a, 1), s], table[(a, -1), t] = t, s
        pushes += [(a, 1), (a, -1)]
    return Box(range(n), pushes, lambda m, s: table.get((m, s)), lambda s: s == 0)


def game_to_box(n, letters, moves, eyes, goal):
    """The reduction of section 1.5. A game with listed states becomes a box with reversible
    pushes and loose parts that can always go back."""
    states, look, cls, table = [], {}, {}, {}

    def add(s, view, group):
        states.append(s)
        look[s], cls[s] = view, group

    def move(m, s, t):
        table[m, s], table[("back", m), t] = t, s

    for t in range(n):
        add(("at", t), eyes[t], ("at", t))
    for t in range(n):
        if t in goal:
            continue
        for m in range(letters):
            add(("mid", t, m), (eyes[t], m), ("mid", t, m))
            move(("m", m), ("at", t), ("mid", t, m))
            add(("win", t, m), "win", ("win", t, m))
            move("go", ("mid", t, m), ("win", t, m))
            for u in moves[t, m]:
                add(("mid", t, m, u), (eyes[t], m), ("mid", t, m))
                add(("at", u, t, m), eyes[u], ("at", u))
                move("go", ("mid", t, m, u), ("at", u, t, m))
                if u in goal:
                    continue
                for k in range(letters):
                    add(("win", u, t, m, k), "win", ("win", u, t, m, k))
                    move(("m", k), ("at", u, t, m), ("win", u, t, m, k))
    pushes = [("m", m) for m in range(letters)] + ["go"]
    pushes += [("back", m) for m in pushes]
    return Box(states, pushes, lambda m, s: table.get((m, s)),
               lambda s: s[0] == "win" or (s[0] == "at" and s[1] in goal),
               cls=lambda s: cls[s], look=lambda s: look[s])


class WorstCase(unittest.TestCase):
    def test_criterion(self):
        rng, seen = random.Random(1), [0, 0]
        for _ in range(600):
            box = random_loose(rng)
            self.assertTrue(only_block(box))
            routes = sure_routes(box)
            good = len(routes) == len(box.groups)
            values = [sure_win(box, x) for x in starts(box)]
            self.assertEqual(good, None not in values)
            seen[good] += 1
            if good:
                longest = max(k for k, _ in routes.values())
                self.assertLessEqual(max(values), len(box.groups) * longest)
        self.assertGreater(min(seen), 50)

    def test_examples(self):
        box = two_exits()
        self.assertIsNone(sure_win(box, [0, 1]))
        self.assertEqual(distances(box), {0: 1, 1: 1, 2: 0})
        box = slippery()
        self.assertTrue(only_block(box))
        self.assertEqual(len(sure_routes(box)), 3)
        self.assertEqual(sure_win(box, range(4)), 2)
        self.assertIsNone(sure_win(box, range(4), feel=False))

    def test_hard_games(self):
        rng, seen = random.Random(2), [0, 0]
        for _ in range(150):
            n, letters = 4, 2
            goal = {3}
            eyes = [rng.randrange(2) for _ in range(3)] + ["win"]
            moves = {(t, m): rng.sample(range(n), rng.choice((1, 1, 2)))
                     for t in range(n) for m in range(letters)}
            game = Box(range(n), range(letters), lambda m, s: s, lambda s: s in goal)
            # The game itself, played on sets of states.
            value = self.game_value(moves, eyes, goal, letters)
            box = game_to_box(n, letters, moves, eyes, goal)
            got = sure_win(box, box.groups["at", 0][:1])
            self.assertEqual(value is None, got is None)
            if value is not None:
                self.assertEqual(got, 2 * value)
            seen[value is None] += 1
        self.assertGreater(min(seen), 20)

    @staticmethod
    def game_value(moves, eyes, goal, letters):
        after, todo = {}, [frozenset([0])]
        while todo:
            x = todo.pop()
            if x in after:
                continue
            after[x] = []
            if x <= goal:
                continue
            for m in range(letters):
                split = {}
                for s in x:
                    for t in moves[s, m]:
                        split.setdefault(eyes[t], set()).add(t)
                after[x].append([frozenset(y) for y in split.values()])
                todo += after[x][-1]
        value = {x: 0 for x in after if x <= goal}
        k = 0
        while True:
            k += 1
            new = {x: k for x in after if x not in value
                   and any(all(y in value for y in ys) for ys in after[x])}
            if not new:
                return value.get(frozenset([0]))
            value.update(new)


class FairChance(unittest.TestCase):
    def test_formulas(self):
        for n in range(1, 8):
            for d in range(1, 5):
                for j in range(n + 1):
                    self.assertEqual(fiddle_time(staircase(n, d), n - j), no_trap_bound(d, n, j))
            for j in range(n + 1):
                self.assertEqual(fiddle_time(corridor(n), n - j), paired_bound(2, n, j))
        for k in range(1, 7):
            self.assertEqual(fiddle_time(rings(k), 1 << (k - 1)), paired_bound(k, 2**k - 1))
            far = distances(rings(k))
            self.assertEqual(far[1 << (k - 1)], 2**k - 1)
            full = 2**k - 1
            self.assertEqual(fiddle_time(rings(k), full), paired_bound(k, full, far[full]))
            for up in (Fraction(1, 2), Fraction(1, 3)):
                time = fiddle_time(pins(k), (0,) * k, pin_shake(k, up))
                self.assertEqual(time, 1 + 1 / up**k)

    def test_bounds(self):
        rng, tight = random.Random(3), 0
        for _ in range(1500):
            n = rng.randint(2, 7)
            box = random_paired(rng, n)
            dist = distances(box)
            if len(dist) < n:
                continue
            d = len(box.pushes)
            for s in box.states:
                time = fiddle_time(box, s)
                self.assertLessEqual(time, paired_bound(d, n - 1, dist[s]))
                self.assertLessEqual(time, no_trap_bound(d, max(dist.values()), dist[s]))
                tight += time == paired_bound(d, n - 1, dist[s]) and dist[s] > 1
        self.assertGreater(tight, 0)
        for _ in range(500):
            n, d = rng.randint(2, 6), rng.randint(1, 3)
            table = {(m, s): rng.randrange(n) for m in range(d) for s in range(1, n)}
            box = Box(range(n), range(d), lambda m, s: table.get((m, s)), lambda s: s == 0)
            dist = distances(box)
            if len(dist) < n:
                continue
            for s in box.states:
                self.assertLessEqual(fiddle_time(box, s),
                                     no_trap_bound(d, max(dist.values()), dist[s]))

    def test_twin_pushes(self):
        """Reversible, but two pushes lead down and share one reversal: slow."""
        for n in range(1, 9):
            def go(m, s):
                t = s + 1 if m == 0 else s - 1
                return t if 0 <= t <= n else None
            box = Box(range(n + 1), range(3), go, lambda s: s == n)
            self.assertEqual(fiddle_time(box, 0), 3 * (2 ** (n + 1) - 2 - n))
            if n >= 4:
                self.assertGreater(fiddle_time(box, 0), paired_bound(3, n))

    def test_fair_shaking(self):
        """Paired pushes and loose parts that lie in every place with equal chance."""
        rng, tried = random.Random(4), 0
        for _ in range(400):
            n = rng.randint(3, 7)
            box = random_paired(rng, n)
            group = [0] + [rng.randint(1, 3) for _ in range(n - 1)]
            mates = {s: [t for t in range(n) if group[t] == group[s]] for s in range(n)}
            share = {s: {t: Fraction(1, len(mates[s])) for t in mates[s]} for s in range(n)}
            d = len(box.pushes)
            q = [[sum(Fraction(1, d) * share[box.step(m, s)].get(t, 0) for m in box.pushes)
                  for t in range(n)] for s in range(n)]
            # Cheapest way from the goal back to every state.
            cost = {0: Fraction(0)}
            for _ in range(n):
                for u in list(cost):
                    for v in range(n):
                        if q[u][v] and v != u:
                            c = cost[u] + 1 / q[u][v]
                            cost[v] = min(cost.get(v, c), c)
            if len(cost) < n:
                continue
            tried += 1
            for s in range(1, n):
                self.assertLessEqual(fiddle_time(box, s, lambda t: share[t]), n * cost[s])
        self.assertGreater(tried, 50)


class Tilting(unittest.TestCase):
    def test_patterns(self):
        curve = [(1, i, i * i) for i in range(1, 8)]
        for k in range(1, 8):
            self.assertEqual(tilt_patterns(curve[:k]), k * k - k + 2)
        flat = [(1, i) for i in range(1, 7)]
        for k in range(1, 7):
            self.assertEqual(tilt_patterns(flat[:k]), 2 * k)
        self.assertEqual(conflict([(1, 0, 0), (-1, 0, 0), (0, 1, 0)]), (0, 1))
        self.assertTrue(one_tilt([(1, 0, 0), (0, -1, 0), (0, 0, 1)]))

    def test_gordan(self):
        """Every pattern called possible is reached by some tilt of a fine grid, and no other."""
        channels = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 2, -1)]
        seen = set()
        for g in product(range(-4, 5), repeat=3):
            v = [sum(a * b for a, b in zip(g, c)) for c in channels]
            if all(v):
                seen.add(tuple(x > 0 for x in v))
        for signs in product((1, -1), repeat=4):
            able = one_tilt([tuple(s * x for x in c) for s, c in zip(signs, channels)])
            self.assertEqual(able, tuple(s > 0 for s in signs) in seen)


if __name__ == "__main__":
    unittest.main()
