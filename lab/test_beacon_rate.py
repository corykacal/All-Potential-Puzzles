"""Blind Beacon for k silent omissions. See research/tilt/beacon_rate.md."""
from collections import Counter
from itertools import count, product
from unittest import TestCase, main

if __package__:
    from .test_tilt_beacon import decoded
    from .tilt_beacon import BOARD, COMMANDS, TARGET
else:
    from test_tilt_beacon import decoded
    from tilt_beacon import BOARD, COMMANDS, TARGET


def script(k):
    """A shortest forward script, for k >= 0."""
    if k < 0:
        raise ValueError("negative omission budget")
    K = k + 1
    s = K // 2
    h = K - s
    return ("z"*K + "y"*h + "x"*h + "Z"*h + "yxZ"*s + "y"*h
            + "X"*K + "z"*K + "Y"*K + "X"*K + "Z"*K)


def columns():
    maps, _ = decoded()
    ordered = sorted(BOARD)
    assert ordered.index(TARGET) == 10
    return {c: tuple(ordered.index(maps[c][p]) for p in ordered) for c in COMMANDS}


def advance(d, column):
    return tuple(min(d[i] + 1, d[j]) for i, j in enumerate(column))


def backward(d, cols, updates):
    for c in updates:
        d = advance(d, cols[c])
    return d


def shortest(cols, k):
    """Exact BFS for small budgets. One capped byte per chamber.

    At depth t the table counts each shortest prefix of updates once.
    Prepending the next command builds the actual word backwards.
    """
    K = k + 1
    base = bytes(10) + bytes((K, 0))
    finish = bytes([K])*12
    front = {base: 1}
    seen = {base}
    for length in count(1):
        layer = Counter()
        for d, weight in front.items():
            for column in cols.values():
                child = bytes(advance(d, column))
                if child not in seen:
                    layer[child] += weight
        if finish in layer:
            return length, layer[finish]
        if not layer:
            return None
        seen.update(layer)
        front = layer


class BeaconRate(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cols = columns()

    def test_first_cut(self):
        D = {0, 1, 2, 3, 4, 8, 11}
        exits = {(c, i, f[i]) for c, f in self.cols.items() for i in D if f[i] not in D}
        self.assertEqual(exits, {("X", 1, 6)})
        for group, charge in [({5, 6, 7, 9}, "Z"), ({5, 6, 7}, "X"),
                              ({5, 6}, "Y"), ({6}, "z")]:
            self.assertEqual({c for c, f in self.cols.items()
                              if any(f[i] not in group | D for i in group)}, {charge})

        def rules(bits):
            return ((not bits[5] or not bits[9]) and
                    (not bits[6] or not (bits[9] or bits[10])))

        # Positivity alone evolves by the preimage under each command.
        for a, b, c, d, e in product((0, 1), repeat=5):
            old = (0, 0, 0, 0, 0, a, b, c, 0, d, e, 0)
            if rules(old):
                for cmd, f in self.cols.items():
                    new = advance(old, f)
                    if new[1]:
                        self.assertEqual(cmd, "X")
                        self.assertEqual({i for i, v in enumerate(new) if v}, {1, 6})
                    else:
                        self.assertTrue(rules(new))
                        self.assertFalse(any(new[i] for i in D))

    def test_second_cut(self):
        E = {0, 3, 5, 7, 8, 9, 10, 11}
        others = set(range(12)) - {2}
        self.assertTrue({self.cols["z"][i] for i in others} <= E)
        self.assertEqual(self.cols["Z"][9], 10)
        for group, allowed in [(E, "Z"), (others, ""), ({10}, "z"),
                               ({3, 4}, "y"), ({3}, "Z"), ({8, 11}, "x"),
                               ({9, 10}, "xyY"), ({8}, "xY"), ({11}, "y")]:
            self.assertEqual({c for c, f in self.cols.items()
                              if any(f[i] not in group for i in group)}, set(allowed))

    def test_backward_recipe(self):
        for K in (*range(1, 32), 100, 101):
            s = K // 2
            h = K - s
            word = script(K - 1)
            self.assertEqual(len(word), 9*K + h)
            d = (0,)*10 + (K, 0)
            self.assertEqual(backward(d, self.cols, word[::-1]), (K,)*12)
            d = backward(d, self.cols, word[::-1][:5*K])
            self.assertEqual(d, (0, K, 0, 0, 0, 0, K, 0, 0, 0, 0, 0))
            d = backward(d, self.cols, "y"*h)
            for i in range(s + 1):
                self.assertEqual(d, (i, K, h+i, i, h+i, i, K, i, i, min(i, 2), 0, i))
                if i < s:
                    d = backward(d, self.cols, "Zxy")
            d = backward(d, self.cols, "Z"*h)
            self.assertEqual(d, (K,)*7 + (s, s, 0, 0, s))
            self.assertEqual(backward(d, self.cols, word[:3*h + K][::-1]), (K,)*12)

    def test_all_omissions_forward(self):
        for k in range(18):
            possible = [set(range(12))] + [set() for _ in range(k)]
            for c in script(k):
                f = self.cols[c]
                possible = [{f[i] for i in prev} | (possible[j-1] if j else set())
                            for j, prev in enumerate(possible)]
            self.assertEqual(possible, [{10}]*(k + 1))

    def test_shortest_counts(self):
        for k, number in enumerate((1, 16, 30050, 1103088)):
            self.assertEqual(shortest(self.cols, k), (len(script(k)), number))


if __name__ == "__main__":
    main()
