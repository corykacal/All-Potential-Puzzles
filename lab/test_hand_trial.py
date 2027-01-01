"""Independent wiring and shortest-path checks for Night Line."""
import itertools
import unittest
from collections import Counter
from heapq import heappop, heappush

if __package__:
    from . import hand_trial as game
    from .weave_puzzle import interlace
else:
    import hand_trial as game
    from weave_puzzle import interlace


def weighted_minimum(n, weights):
    """Dijkstra on literal single circuits with unlimited center keys."""
    legal = {s for s in map("".join, itertools.product("LCR", repeat=n))
             if game.trace(s) == 1}
    home, goal = "L"*n, "L"*(n-1)+"R"
    costs, queue = {home: 0}, [(0, home)]
    while queue:
        cost, v = heappop(queue)
        if cost != costs[v]:
            continue
        if v == goal:
            return cost
        for i, c in enumerate(v):
            for replace in ("LR" if c == "C" else "C"):
                u = v[:i]+replace+v[i+1:]
                alt = cost+weights[i]
                if u in legal and alt < costs.get(u, alt+1):
                    costs[u] = alt
                    heappush(queue, (alt, u))
    raise AssertionError("missing route")


class NightLine(unittest.TestCase):
    def test_counter_shortcut(self):
        def table(s):
            for i, c in enumerate(s):
                if i and c == "C":
                    if s[i-1] != "R":
                        return False
                    for j in range(i-1):
                        if s[j] == "R" and s[j+1] != "C":
                            return False
            return True

        for n in range(1, 5):
            for v in map("".join, itertools.product("LCR", repeat=n)):
                self.assertEqual(table(v), game.trace(v) == 1, v)
        self.assertFalse(table("RRCRC"))
        self.assertEqual(game.trace("RRCRC"), 1)
        self.assertGreater(game.trace("RRCRL"), 1)

    def test_diagram_incidence(self):
        for n in range(1, 14):
            rows = interlace(*game.diagram(n))
            expected = [0]*(3*n)
            expected[0] = 1
            for i in range(n):
                p, q = 3*i+1, 3*i+2
                expected[p] |= 1 << p
                for j in range(i+1):
                    expected[p] |= 1 << (3*j+2)
                    expected[3*j+2] |= 1 << p
                if i+1 < n:
                    expected[q] |= 1 << (q+1)
                    expected[q+1] |= 1 << q
            self.assertEqual(rows, tuple(expected))

    def test_clicks_and_run_test_on_every_setting(self):
        for n in range(1, 9):
            for v in map("".join, itertools.product("LCR", repeat=n)):
                ok = game.trace(v) == 1
                self.assertEqual(game.single(v), ok, v)
                if ok:
                    for i, c in enumerate(v):
                        if c != "C" or i == 0:
                            continue
                        self.assertEqual(v[i-1], "R")
                        # A parked signal may be trapped by later ones.
                        if i >= 2 and v[i-2] == "R":
                            for end in "LR":
                                self.assertGreater(game.trace(v[:i]+end+v[i+1:]), 1)

    def test_one_key_path(self):
        for n in range(1, 9):
            states = game.replay(n, 1, game.construct(n, 1))
            self.assertEqual(len(set(states)), 2**(n+1)-1)
            for t, state in enumerate(states[::2]):
                bits = sum(1 << i for i, c in enumerate(state) if c == "R")
                self.assertEqual(bits, t ^ (t >> 1))
                neighbours = sum(game.trace(state[:i]+"C"+state[i+1:]) == 1
                                 for i in range(n))
                self.assertEqual(neighbours, 1 if t in (0, 2**n-1) else 2)

    def test_moves_at_all_keys(self):
        for n, minima in enumerate(((2,), (6,), (14, 12), (30, 20), (62, 32, 30),
                                   (126, 52, 42), (254, 84, 58, 56),
                                   (510, 132, 82, 72)), 1):
            for keys, minimum in enumerate(minima, 1):
                moves = game.search(n, keys)
                self.assertEqual(len(moves), minimum)
                game.replay(n, keys, moves)
                self.assertEqual(minimum == n*(n+1), keys >= (n+1)//2)

    def test_per_signal_optima(self):
        for n in range(1, 16):
            keys = (n+1)//2
            moves = game.construct(n, keys)
            states = game.replay(n, keys, moves)
            self.assertEqual(max(s.count("C") for s in states), keys)
            counts = Counter(map(abs, moves))
            self.assertEqual(tuple(counts[i] for i in range(1, n+1)), game.counts(n, keys))
            self.assertEqual(len(moves), n*(n+1))
            if n < 10:
                once = Counter(map(abs, game.construct(n, 1)))
                self.assertEqual(tuple(once[i] for i in range(1, n+1)), game.counts(n, 1))

    def test_one_charged_signal_at_a_time(self):
        for n in range(1, 7):
            for i in range(n):
                weights = tuple(int(i == j) for j in range(n))
                self.assertEqual(weighted_minimum(n, weights), 2*(n-i))
            weights = tuple((7*i+2) % 5 for i in range(n))
            self.assertEqual(weighted_minimum(n, weights),
                             sum(x*y for x, y in zip(weights, game.counts(n, n))))

    def test_interruption_and_dead_end(self):
        moves = game.construct(4, 2)
        self.assertEqual(game.replay(4, 2, moves)[10], "RCRC")
        self.assertEqual(game.trace("RCRC"), 1)
        self.assertEqual(game.trace("RLRC"), 2)
        self.assertEqual(game.trace("RRRC"), 2)
        with self.assertRaises(ValueError):
            game.replay(4, 1, moves)
        with self.assertRaises(ValueError):
            game.replay(4, 2, (4,))

    def test_input_limits(self):
        for n, keys in ((0, 1), (1, 0), (5, 2)):
            with self.assertRaises(ValueError):
                game.construct(n, keys)
        for click in (0, 5, -1):
            with self.assertRaises(ValueError):
                game.step("LLLL", click)
        with self.assertRaises(ValueError):
            game.replay(2, 1, (1,))
        with self.assertRaises(ValueError):
            game.trace("LR?")


if __name__ == "__main__":
    unittest.main()
