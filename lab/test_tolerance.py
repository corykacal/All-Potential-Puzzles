"""Independent integer-price search for the triangular record family.

    python -B -m unittest lab.test_tolerance
    python -B lab/test_tolerance.py --full

The full run checks all 18 combinations k=1..3, d=1..k, gap=1..3.
The exhaustive search knows no price construction or predicted minimum.
"""
import sys
import unittest
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import inf
if __package__:
    from .tolerance import compile_board, robust_board
else:
    from tolerance import compile_board, robust_board


def triangle(k):
    return ["0"*i + "1"*(k-i) for i in range(k)]


def audit(matrix, copies):
    """Measure G and H from raw rows. Zero means absent.

    A first-hit detour has one or more two-step returns to the start,
    then one direct pair. Removing all but one return strictly lowers
    the price and retains a reversal. Enumerating four steps suffices.
    """
    records = defaultdict(list)
    returns = []
    for entrances, exits in copies:
        if len(entrances) != len(matrix) or len(exits) != len(matrix[0]):
            raise ValueError("Wrong number of IDs")
        if any(type(p) is not int or p < 0 for row in (entrances, exits) for p in row):
            raise ValueError("Expected nonnegative integer entries")
        for i, a in enumerate(entrances):
            if a:
                returns.extend(a+b for b in entrances if b)
                for j, b in enumerate(exits):
                    if b:
                        records[i, j].append(a+b)
    good, bad = [], []
    for i, j in product(range(len(matrix)), range(len(matrix[0]))):
        prices = sorted(records[i, j])
        if matrix[i][j] == "1":
            if not prices:
                raise ValueError("Unrepresented good pair")
            good.append(prices.pop(0))
        bad.extend(prices)  # Includes any second encoding, even at the same price.
    return max(good), min(bad + [loop+finish for loop in returns for finish in good])


def candidates(k, cap, gap):
    """Exhaust the local row tables without assuming monotone prices.

    A row used by no good record can be deleted. Two live entrances with
    the same ID on one copy are impossible: the cheaper can replace the
    dearer on a successful pair, duplicating it. Likewise for exits. IDs
    may recur freely across copies. Positive prices imply every live row
    costs at most cap-1. A signature keeps exactly the data needed when
    adding other copies: affordable pairs and both minimum costs.
    """
    representatives = {}
    for entrances in product(range(cap), repeat=k):
        active = [(i, a) for i, a in enumerate(entrances) if a]
        if not active:
            continue
        first = min(a for i, a in active)
        choices = [[(0, 0)] for _ in range(k)]
        for price in range(1, cap):
            if any(cap < a+price < cap+gap for i, a in active):
                continue
            hits = [i for i, a in active if a+price <= cap]
            if not hits:
                continue
            # A cheap exit at ID j must satisfy i <= j for EVERY hit.
            for j in range(max(hits), k):
                mask = sum(1 << (i*k+j) for i in hits)
                choices[j].append((price, mask))
        for selection in product(*choices):
            hits = sum(mask for price, mask in selection)  # distinct exit bits
            if not hits:
                continue
            exits = tuple(price for price, mask in selection)
            direct = first + min(p for p in exits if p)
            if 2*first + direct >= cap+gap:
                representatives.setdefault((hits, first, direct), (entrances, exits))
    return representatives


def minima(k, gap, ceiling=12):
    """First feasible cap for each allowed copy count, plus witnesses."""
    required = sum(1 << (i*k+j) for i in range(k) for j in range(i, k))
    answers = {}
    for cap in range(2, ceiling+1):
        options = candidates(k, cap, gap)

        def cover(missing, left, entry=inf, finish=inf):
            if not missing:
                return ()
            if not left:
                return None
            pivot = missing & -missing
            for (hits, a, b), rows in options.items():
                if not hits & pivot or hits & ~missing:
                    continue
                if left == 1 and hits != missing:
                    continue
                lo, price = min(entry, a), min(finish, b)
                # A return via the cheapest entrance can precede the
                # cheapest finish, even when they use different copies.
                if 2*lo + price < cap+gap:
                    continue
                rest = cover(missing ^ hits, left-1, lo, price)
                if rest is not None:
                    return (rows,) + rest
            return None

        for d in range(1, k+1):
            if d not in answers:
                witness = cover(required, d)
                if witness is not None:
                    answers[d] = (cap, witness)
        if len(answers) == k:
            return answers
    raise AssertionError("Search ceiling reached without finding every optimum")


FULL = __name__ == "__main__" and "--full" in sys.argv


class ToleranceTests(unittest.TestCase):
    def test_illegal_price_sources(self):
        # Reversing one entrance and finishing on a different copy.
        self.assertEqual(audit(triangle(2), [((1, 0), (4, 4)), ((0, 2), (0, 1))]), (5, 5))
        # A redundant ID pair at the same price destroys uniqueness.
        self.assertEqual(audit(["1"], [((3,), (2,)), ((2,), (3,))]), (5, 5))
        # The lower triangle can be cheaper than some required record.
        self.assertEqual(audit(triangle(2), [((3, 1), (1, 3))]), (6, 2))
        with self.assertRaises(ValueError):
            audit(triangle(2), [((1, 0), (1, 1))])

    def test_minima(self):
        cases = product(range(1, 4), repeat=2) if FULL else [(1, 3), (2, 2), (3, 1)]
        for k, gap in cases:
            answers = minima(k, gap)
            for d, (cap, witness) in sorted(answers.items()):
                with self.subTest(k=k, d=d, gap=gap):
                    g, h = audit(triangle(k), witness)
                    self.assertLessEqual(len(witness), d)
                    self.assertEqual(g, cap)
                    self.assertGreaterEqual(h-g, gap)
                    r = (k+d-1)//d
                    self.assertEqual(cap, (r*gap+1)//2 + (r-1)*gap + 1)
                    if FULL:
                        print(f"k={k} d={d} gap={gap} G={g} H={h}")

    def measure(self, matrix, board):
        copies = [(c["entrances"], c["exits"]) for c in board["copies"]]
        g, h = audit(matrix, copies)
        self.assertEqual((g, h), (board["max_good"], board["min_bad"]))
        self.assertEqual(board["rows"], sum(p > 0 for pair in copies for row in pair for p in row))
        return g, h

    def test_compiler(self):
        for k in range(1, 4):
            matrix = triangle(k)
            for gap in range(1, 4):
                for d in range(1, k+1):
                    r = (k+d-1)//d
                    with self.subTest(k=k, d=d, gap=gap):
                        board = compile_board(matrix, gap=gap, height=r)
                        self.assertLessEqual(len(board["copies"]), d)
                        g, h = self.measure(matrix, board)
                        self.assertGreaterEqual(h-g, gap)
                        self.assertEqual(g, (r*gap+1)//2 + (r-1)*gap + 1)

    def check_error(self, matrix, error):
        board = robust_board(matrix, error)
        g, h = self.measure(matrix, board)
        e = Fraction(error)
        self.assertEqual(Fraction(board["relative_error"]), e)
        self.assertEqual((1+e)*g, board["cap"])
        self.assertLess(board["cap"], (1-e)*h)
        return len(board["copies"])

    def test_relative_boundaries(self):
        # At equality the cheap and expensive intervals must not touch.
        for error, count in [("0", 1), ("1249/10000", 1), ("1/8", 2),
                             ("1999/10000", 2), ("1/5", 3), ("4999/10000", 3)]:
            self.assertEqual(self.check_error(triangle(3), error), count)
        for error in ["-1/9", "1/2", "5/9"]:
            with self.assertRaises(ValueError):
                robust_board(triangle(3), error)

    def test_rectangles(self):
        sizes = product(range(1, 4), repeat=2) if FULL else [(2, 3)]
        for m, n in sizes:
            for mask in range(1, 1 << (m*n)):
                bits = format(mask, f"0{m*n}b")
                matrix = [bits[i:i+n] for i in range(0, len(bits), n)]
                with self.subTest(matrix=matrix):
                    for error in ("0", "1/8", "1/5", "49/100"):
                        self.check_error(matrix, error)
                    for height in range(1, min(m, n)+1):
                        board = compile_board(matrix, height=height, gap=3)
                        g, h = self.measure(matrix, board)
                        self.assertLessEqual(board["height"], height)
                        self.assertEqual(board["cap"], g)
                        self.assertGreaterEqual(h-g, 3)


if __name__ == "__main__":
    if FULL:
        sys.argv.remove("--full")
    unittest.main()
