"""Price physical halfspaces independently of the phase puzzle transfer solver."""
from fractions import Fraction as F
from itertools import product
from math import log
import unittest

if __package__:
    from .convex_words import simplex
    from .phase_puzzle import baseline, geometry, orbit, slot, solve, sweep
else:
    from convex_words import simplex
    from phase_puzzle import baseline, geometry, orbit, slot, solve, sweep


def direct(choices, kappa):
    """LP in world poses with absolute coordinate differences, no phase recurrence."""
    record = "S"+choices+"F"
    n = len(record)
    size = 3*n+3*(n-1)
    rows = []
    for i, c in enumerate(record):
        for coeffs, cap in slot(c, i, kappa):
            row = [0]*size
            row[3*i:3*i+3] = coeffs
            rows.append((row, cap))
        if i:
            for k, sign in product(range(3), (-1, 1)):
                row = [0]*size
                row[3*i+k], row[3*i+k-3] = sign, -sign
                row[3*n+3*(i-1)+k] = -1
                rows.append((row, 0))
    tolls = [1]*3+[0]*(3*(n-2))+[1]*(3*n)
    result = simplex(rows, [-v for v in tolls])
    return n+2+sum(v*t for v, t in zip(result, tolls))


class PhasePuzzle(unittest.TestCase):
    def test_world_halfspaces(self):
        for kappa in (2, F(5, 2)):
            self.assertEqual(len(geometry(kappa)), 8)
            for letters in product("UD", repeat=3):
                record = "".join(letters)
                path = solve(3, kappa, record)
                self.assertEqual(direct(record, kappa), path["price"])

    def test_five_crossings(self):
        path = solve()
        self.assertEqual(path["labels"], ["S0", "U1", "D2", "U0", "F1"])
        self.assertEqual(path["price"], F(2633, 30))
        self.assertEqual(path["cap"], 88)
        self.assertTrue(path["win"])
        for letters in product("UD", repeat=3):
            record = "".join(letters)
            self.assertEqual(solve(3, 2, record)["win"], record == "UDU")
        self.assertEqual(solve(9)["fee"], F(13, 24))

    def test_more_rounds(self):
        path = solve(9)
        record = "".join(c[0] for c in path["labels"][1:-1])
        self.assertEqual(direct(record, 2), path["price"])
        self.assertEqual(min(solve(9, 2, "".join(s))["price"]
                             for s in product("UD", repeat=9)), path["price"])

    def test_two_sweeps(self):
        nodes = [0, 2, 3, 4, 5, 6]
        edges = [(1, 0, "U"), (2, 1, "U"), (2, 2, "D"), (5, 3, "D")]
        for prices in product(range(3), repeat=4):
            self.assertEqual(sweep(nodes, edges, prices),
                             [min((prices[j]+abs(y-x), j, c) for y, j, c in edges)
                              for x in nodes])

    def test_rotation_bound_and_survey(self):
        fees = solve(597, survey=True)
        self.assertEqual(sum(fee <= F(2, 5) for fee in fees), 43)
        for i, fee in enumerate(fees):
            m = 6*i+3
            phase = (m*log(2)-log(1.5)) / log(6)
            self.assertGreaterEqual(float(fee)+1e-11, abs(phase-round(phase))*log(6))
            self.assertEqual(6**(m+1) % fee.denominator, 0)
            self.assertNotEqual(fee, F(2, 5))
            if i < 10:
                self.assertEqual(fee, solve(m)["price"] - baseline(m))
        self.assertTrue(all(F(1) <= x <= F(6) for x in orbit(300, F(5, 2))))

    def test_end_of_alternation(self):
        fees = solve(99, F(21, 10), survey=True)
        self.assertEqual([x <= F(2, 5) for x in fees[:16]], [True, False]*8)
        self.assertGreater(fees[16], F(43, 100))
        self.assertLess(fees[16], F(431, 1000))
        self.assertEqual(solve(99, F(21, 10))["fee"], fees[16])

    def test_close_dials(self):
        count = 9
        delta = F(1, 6**(2*count+5))
        for length in (3, 9):
            for letters in product("UD", repeat=length):
                word = "".join(letters)
                a = solve(length, 2, word)["price"]
                b = solve(length, 2+delta, word)["price"]
                self.assertEqual(a//1, b//1)
                self.assertNotEqual(a % 1, 0)
                self.assertNotEqual(b % 1, 0)
                self.assertLessEqual(abs(a-b), 9*length*delta)


if __name__ == "__main__":
    unittest.main()
