"""Independent integer counts for research/words/sidon_words.md. No generated files."""

from itertools import combinations_with_replacement, product
from math import factorial, prod
import unittest


PRICES = (0, 4, 5, 7)


def board(length, shift=0):
    """Return command prices and all permitted cumulative meter settings."""
    if length < 4 or shift < 0:
        raise ValueError("Length must be at least four and shift nonnegative")
    target = 4 * length
    layers = [(0,), (0, 4, 5)]
    layers.extend(tuple(4 + 4*i + u for u in (0, 1, 4)) for i in range(length - 3))
    layers.extend((tuple(target - r for r in (4, 5, 7)), (target,)))
    return tuple(x + shift for x in PRICES), [
        tuple(x + i*shift for x in layer) for i, layer in enumerate(layers)
    ]


def count(prices, layers):
    """Count words from prices alone. Check every listed state is on a win."""
    frontier = {layers[0][0]: 1}
    for layer in layers[1:]:
        frontier = {v: sum(frontier.get(v-p, 0) for p in prices) for v in layer}
        if min(frontier.values()) == 0:
            raise AssertionError("Unreachable state")
    targets = set(layers[-1])
    for layer in reversed(layers[:-1]):
        sources = {v for v in layer if any(v+p in targets for p in prices)}
        if sources != set(layer):
            raise AssertionError("Dead state")
        targets = sources
    return frontier[layers[-1][0]]


def formula(length):
    k = length - 4
    correction = (2, 1, -1, -2, -1, 1)[k % 6]
    answer, rem = divmod(25 * 2**k + correction, 3)
    if rem:
        raise ArithmeticError("Nonintegral path count")
    return answer


def shapes(length, states, largest):
    """Every nonempty multiset shape fitting these budgets, up to renaming."""
    for i in range(1, min(length, states-1, largest) + 1):
        yield (i,)
        for rest in shapes(length-i, states // (i+1), i):
            yield (i,) + rest


def block(shape):
    d = sum(shape)
    slots = prod(i+1 for i in shape) - 1
    words = factorial(d) // prod(factorial(i) for i in shape)
    return d, slots, words


def best_cubes(d, states):
    """All mixes of 1-, 2-, 3- and 4-letter cubes with the given length."""
    best = 0
    choices = []
    for c in range(d//4 + 1):
        for b in range((d-4*c)//3 + 1):
            for a in range((d-4*c-3*b)//2 + 1):
                f = d - 4*c - 3*b - 2*a
                if 1 + f + 3*a + 7*b + 15*c > states:
                    continue
                words = 2**a * 6**b * 24**c
                if words > best:
                    best, choices = words, []
                if words == best:
                    choices.append((f, a, b, c))
    return best, choices


class SidonWords(unittest.TestCase):
    def test_pair_uniqueness_and_shift(self):
        for shift in (0, 1, 17):
            prices, layers = board(122, shift)
            self.assertEqual(len({a+b for a, b in combinations_with_replacement(prices, 2)}), 10)
            self.assertEqual(layers[-1], ((4+shift)*122,))
            self.assertEqual(sum(map(len, layers)), 365)
            self.assertEqual(count(prices, layers), 2769224991218574735216264708917384533)
            self.assertEqual(22*sum(prices[:1] + prices[2:]) + 14*sum(prices), layers[-1][0])

    def test_direct_enumeration_and_formula(self):
        for d in range(4, 9):
            prices, layers = board(d)
            ways = 0
            for word in product(prices, repeat=d):
                v = 0
                for i, x in enumerate(word, 1):
                    v += x
                    if v not in layers[i]:
                        break
                else:
                    ways += 1
            self.assertEqual(ways, formula(d))
        for d in range(4, 161):
            self.assertEqual(count(*board(d)), formula(d))

    def test_first_crossing(self):
        for t in range(1, 22):
            d, a, b = 17*t+3, 3*t+1, 2*t
            self.assertEqual((3*a + 4*b, 1 + 7*a + 15*b), (d, 3*d-1))
            self.assertEqual(6**a * 24**b, 6*124416**t)
            self.assertEqual(count(*board(d)) > 6**a * 24**b, t >= 7)
        self.assertGreater(25*2**118 - 2, 18*124416**7)
        self.assertEqual(2**17*243, 124416*256)

    def test_every_cube_mix(self):
        best, choices = best_cubes(122, 365)
        self.assertEqual(choices, [(0, 0, 22, 14)])
        self.assertEqual(best, 2768757324160515021020876199256129536)
        self.assertEqual(count(*board(122)) - best, 467667058059714195388509661254997)

    def test_all_block_shapes(self):
        self.assertGreater(2187 * 2**17, 2 * 3**17)
        self.assertGreater(32 * 7**17, 3 * 8**17)
        exact = []
        tested = 0
        for shape in shapes(122, 365, 122):
            d, slots, words = block(shape)
            h = slots - d
            lhs, rhs = words**17 * 2**d * 3**h, 2187**d * 32**h
            self.assertLessEqual(lhs, rhs)
            if lhs == rhs:
                exact.append(shape)
            tested += 1
        self.assertEqual(tested, 1667)
        self.assertEqual(exact, [(1, 1, 1), (1, 1, 1, 1)])


if __name__ == '__main__':
    unittest.main()
