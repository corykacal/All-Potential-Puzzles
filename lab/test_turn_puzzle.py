"""Exact checks for the Two Stops rotational puzzle."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import unittest

if __package__:
    from .turn_puzzle import (ONE, S, Root, clicks, counted_lifts, counted_turns, envelope,
                              moments, optimum, prefix, replay, runs, solution)
else:
    from turn_puzzle import (ONE, S, Root, clicks, counted_lifts, counted_turns, envelope,
                             moments, optimum, prefix, replay, runs, solution)


def wing(side):
    return runs([(side, Q(1, 2)), (-side, Q(1, 2))])


class TestTurnPuzzle(unittest.TestCase):
    def test_four_disks_and_a_failed_guess(self):
        self.assertEqual(replay(4, solution(4)),
                         [ONE*2, Root(), ONE, Root(), ONE*Q(1, 2)])
        failed = replay(4, [(S, ONE), (S, ONE)])
        self.assertEqual(failed[-1], ONE*Q(1, 2))
        self.assertEqual(failed[1], S*2)
        # Same 45 and 135 degree endpoints. The intermediate angles
        # are 60, 90 and 120 degrees in the counted variant.
        x = [S, ONE*Q(1, 2), Root(), ONE*Q(-1, 2), S*(-1)]
        self.assertEqual(counted_turns(4), [ONE*i for i in (2, -4, 4, -4, 2)])
        self.assertEqual(replay(4, zip(x, counted_turns(4))), counted_lifts(4))

    def test_powers_and_observations(self):
        for n in range(3, 33):
            for side, sign in product((-1, 1), repeat=2):
                y = replay(n, solution(n, sign, side))
                self.assertEqual(y[-1], ONE*Q(sign, 2))
                for j in range(n):
                    expected = sign * 2**((n-j)//2 - 1) if (n-j) % 2 == 0 else 0
                    self.assertEqual(y[j], ONE*expected)
                for _, p, q in envelope(n):
                    v = sum((y[p+2*i] * ((-1)**i * comb(q, i))
                             for i in range(q+1)), Root())
                    self.assertEqual(v, ONE*Q(sign, 2))
            self.assertEqual(counted_lifts(n), [Root()]*n + [ONE*Q(1, 2)])
            self.assertEqual(optimum(n, True), optimum(n)*2**(n-1))
            self.assertEqual(sum((x*(-1)**j for j, x in enumerate(counted_turns(n))),
                                 Root()), optimum(n, True))

    def test_two_turn_ratio_error_corners(self):
        ideal = replay(4, solution(4))
        for errors in product((-1, 1), repeat=8):
            forward = reverse = ONE
            for j in range(1, 5):
                forward = forward * (S + Root(Q(errors[j-1], 2880)))
                reverse = reverse * (S*(-1) + Root(Q(errors[j+3], 2880)))
                diff = forward + reverse + ideal[j]*(-1)
                # Certify both signed bounds in Q(sqrt(2)) by squaring.
                for sign in (1, -1):
                    left = Q(1, 360) - sign*diff.a
                    if sign*diff.b >= 0:
                        self.assertGreaterEqual(left, 0)
                        self.assertGreaterEqual(left*left, 2*diff.b**2)
                    elif left < 0:
                        self.assertLessEqual(left*left, 2*diff.b**2)

    def test_five_clicks_by_all_competitive_windings(self):
        # Invert the four nonzero-stop equations for every output with T <= 8.
        # At x=0 the optimal extra crank is zero since D0=5*D2-4*D4
        # from the other four stops alone is automatically integral.
        best = {}
        for d2, twice4 in product(range(-8, 9), range(-15, 16, 2)):
            # Triple the signed totals at |x|=1 and |x|=1/2 respectively.
            u, v = 2*twice4-d2, 16*d2-8*twice4
            if abs(u)+abs(v) > 24:
                continue
            for d1, d3 in product(range(-8, 9), repeat=2):
                # Triple the differences between positive and negative stops.
                c, d = 4*d3-d1, 8*(d1-d3)
                travel = Q(max(abs(u), abs(c)) + max(abs(v), abs(d)), 3)
                if travel > 8:
                    continue
                angles = [90] + [a for a, mass in zip((0, 60, 120, 180),
                                                       (u+c, v+d, v-d, u-c)) if mass]
                cost = 2*(max(angles)-min(angles))
                best[cost] = min(best.get(cost, 9), travel)
        for budget in (0, 59, 60, 120, 180, 239, 240, 360):
            plan = clicks(budget)
            optimum_found = min((v for b, v in best.items() if b <= budget), default=None)
            if not plan:
                self.assertIsNone(optimum_found)
                continue
            self.assertEqual(sum((t for _, t in plan), Root()), ONE*optimum_found)
            y = replay(4, plan)
            self.assertEqual(y[-1], ONE*Q(1, 2))
            self.assertTrue(all(not x.b and x.a.denominator == 1 for x in y[:-1]))

    def test_envelope_has_unique_peak(self):
        # Factor the envelope as y^(p/2) (1-y)^b (A+B*y).
        # After clearing positive factors, its derivative is the quadratic
        # (1-2*y)*(c+d*y). Check both remaining endpoint signs exactly.
        for n in range(3, 257):
            terms = envelope(n)
            self.assertEqual(sum(w for w, _, _ in terms), 1)
            self.assertEqual(len(terms), 1 if n % 4 == 0 else 2)
            self.assertTrue(all(p+2*q == n and w > 0 for w, p, q in terms))
            a, p, q = terms[0]
            b = q-1
            slope = 1-2*a
            c = p*a
            d = (p+2)*slope - (p+2*b)*a + 2*c
            self.assertEqual(-2*d, -(p+2*b+2)*slope)
            self.assertGreater(c, 0)
            self.assertGreaterEqual(c+d, 0)
            self.assertGreaterEqual(b, 0)

    def test_loop_in_the_two_switch_records(self):
        # The two arcs run from opposite starting records to either pole.
        a, b = wing(1), wing(-1)
        self.assertEqual(prefix(a, -1, 1), b)
        self.assertEqual(prefix(b, 1, 1), a)
        circle = [moments(prefix(wing(s), -s, Q(k, 8)), 2)
                  for s in (1, -1) for k in range(8)]
        self.assertEqual(len(set(circle)), 16)
        self.assertEqual([tuple(-x for x in p) for p in circle[:8]], circle[8:])

    def test_recover_each_new_top_cell(self):
        for length in range(3, 14):
            for side in (1, -1):
                # Build positive, unequal run lengths with each total fixed.
                top = runs([(side*(-1)**i, Q(i+1, 2*sum(range(1+i%2, length+1, 2))))
                            for i in range(length)])
                t = 2*top[0][1]
                old = runs([(s, x/(1-t) if s == side else x) for s, x in top[1:]])
                self.assertEqual(prefix(old, side, t), top)
                self.assertEqual(prefix(old, side, 1), wing(side))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            solution(2)
        with self.assertRaises(ValueError):
            runs([(1, 1)])
        with self.assertRaises(ValueError):
            prefix(wing(1), 1, -1)


if __name__ == "__main__":
    unittest.main()
