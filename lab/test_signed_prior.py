"""Exact independent checks for research/travel/signed_prior.md."""

from fractions import Fraction as F
from itertools import product
from math import ceil, gcd, isqrt
import unittest


def advance(word, H, u, v, delta=None):
    if delta is None:
        delta = H
    bill = len(word) + 2 + 2 * H + u * word.count("A") + v * word.count("B")
    for letter in word:
        zero, one = {"A": (0, u), "B": (v, 0), "C": (0, 0)}[letter]
        bill += min(zero, delta + one + H)
        delta = min(H, max(-H, delta + one - zero))
    return bill, delta


def poses(letter, shift):
    """Quarter units of h and BOTH interval endpoints in every remaining axis."""
    for h in range(4, 9):
        low = (-4, 0)
        axes = [(h, 12) if letter == "A" else low,
                (12 - h, 12) if letter == "B" else low]
        for point in product(*axes):
            yield (h,) + tuple(t + 4 * shift for t in point)


def reachable(H, u, v):
    found = {H}
    todo = [H]
    while todo:
        value = todo.pop()
        for letter in "AB":
            other = advance(letter, H, u, v, value)[1]
            if other not in found:
                found.add(other)
                todo.append(other)
    return found


class SignedPrices(unittest.TestCase):
    def test_direct_movement(self):
        H, u, v = 3, 2, 4
        reset = (0,) * 3

        def distance(a, b):
            return sum(abs(x - y) * rate for x, y, rate in
                       zip(a, b, (H, u // 2, v // 2)))

        for shift in (0, 1):
            gates = {c: list(poses(c, shift)) for c in "ABC"}
            gates[""] = [reset]
            tables = {(a, b): [[distance(x, y) for x in gates[a]] for y in gates[b]]
                      for a in gates for b in "ABC" if a != b}

            def check(word, costs):
                previous = word[-1:]
                if len(word) % 2:
                    best = min(c + distance(p, reset) for p, c in zip(gates[previous], costs))
                    direct = len(word) + 2 + F(best, 4)
                    extra = u * ("A" in word) + v * ("B" in word)
                    self.assertEqual(direct, advance(word, H, u, v)[0] + shift * extra, word)
                if len(word) < 5:
                    for letter in "ABC":
                        if letter != previous:
                            check(word + letter, [min(x + y for x, y in zip(row, costs))
                                                  for row in tables[previous, letter]])

            check("", [0])

    def test_state_counts_and_suffix(self):
        for p, q in product(range(1, 6), repeat=2):
            if gcd(p, q) != 1:
                continue
            for extra in (0, F(1, 2), 3):
                H = F(p + q + extra, 2)
                states = reachable(H, p, q)
                self.assertEqual(len(states), (int(2 * H) + 1) * (2 * H).denominator)
                k = ceil(2 * H / q)
                for delta in states:
                    cost, end = advance("BC" * k, H, p, q, delta)
                    self.assertEqual((cost - 2 - 2 * H, end), ((2 + q) * k + delta + H, -H))

    def test_dial(self):
        H = F(3, 2)
        for t in sorted({F(a, b) for b in range(2, 13) for a in range(1, b)}):
            u, v = 1 + t, 2 - t
            d = (u / 3).denominator
            self.assertEqual(len(reachable(H, u, v)), d + 1)
            delta = H
            word = "C"
            for _ in range(d - 1):
                letter = "A" if delta <= H - u else "B"
                word += letter + "C"
                delta = advance(letter, H, u, v, delta)[1]
                self.assertLess(abs(delta), H)
            self.assertEqual(delta, H - u)
            word += "BC"
            eps = F(1, 10 * d * d)
            left, mid, right = (advance(word, H, u + z, v - z)[0] for z in (-eps, 0, eps))
            self.assertEqual((2 * mid - left - right) / eps, d)

    def test_irrational_prices(self):
        # Store a + b sqrt(2) exactly. Sign follows from the floor.
        def floor(a, b):
            root = isqrt(2 * b * b)
            return a + (root if b >= 0 else -root - 1)

        def move(pair, H, letter):
            a, b = pair
            a += letter == "A"
            b -= letter == "B"
            if floor(a, b) < -H:
                return -H, 0
            if floor(-a, -b) < -H:
                return H, 0
            return a, b

        small = {(1, 0), (-1, 0), (0, 0), (1, -1), (2, -1), (2, -2), (3, -2)}
        self.assertEqual({move(x, 1, letter) for x in small for letter in "AB"}, small)
        seen = set()
        pair = (4, 0)
        for _ in range(256):
            self.assertNotIn(pair, seen)
            seen.add(pair)
            a, b = pair
            pair = move(pair, 4, "A" if floor(-a, -b) >= -3 else "B")


if __name__ == "__main__":
    unittest.main()
