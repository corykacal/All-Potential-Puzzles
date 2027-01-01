"""Price complete paths independently from compiled residuals and the hidden pairs."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import unittest

if __package__:
    from .convex_words import Gate
    from .residual_counts import Counts, Hidden
    from .signed_gates import Machine
else:
    from convex_words import Gate
    from residual_counts import Counts, Hidden
    from signed_gates import Machine


def alternating(start, length):
    return tuple((start+i) % 2 for i in range(length))


def tour(word, choices, rates):
    """Minimum price over sampled poses, with a fresh choice per visit."""
    zero = (0,)*len(rates)
    frontier = {zero: 0}
    for targets in [choices[a] for a in word]+[[zero]]:
        frontier = {q: min(v+sum(abs(i-j)*c for i, j, c in zip(p, q, rates))
                           for p, v in frontier.items()) for q in targets}
    return frontier[zero]


def independent(word, model):
    """Reprice each independent module using integer contact samples."""
    total = (len(word)+2)*model['rail_price']
    for row in model['modules']:
        h = row['height']
        low = [(x, y) for x in (0, 1) for y in range(h+1)]
        high = [(2+h-y, y) for y in range(h+1)]
        choices = [high, low] if row['costly_letter'] == 0 else [low, high]
        total += tour(word, choices, [row['x_price'], row['y_price']])
    for row in model.get('extra_sliders', []):
        hi = [(x,) for x in row['costly_interval']]
        lo = [(x,) for x in row['other_interval']]
        total += tour(word, [hi, lo] if row['costly_letter'] == 0 else [lo, hi], [row['price']])
    return total


class ResidualCountTests(unittest.TestCase):
    def test_scalar_tour(self):
        # Full intervals and triangles, with a different optimum possible at each visit.
        h = 3
        openings = [[(0, 0), (0, h), (1, 0), (1, h)], [(2+h, 0), (2, h), (2+h, h)]]
        gate = Gate(openings, [(1, 2)], [1])
        for n in (1, 3, 5):
            for start in (0, 1):
                w = alternating(start, n)
                r = sum(w)
                handle = 2*(1+r+h*min(2, r)) if r else 0
                lp = gate.solve(tuple(a+1 for a in w))
                self.assertEqual(lp['costs'], (n+2+handle,))

    def test_all_switches_and_fixed_kit(self):
        for q in range(1, 5):
            reference = Counts(Hidden('0'*q))
            signatures = set()
            for switches in product('01', repeat=q):
                game = Hidden(''.join(switches))
                self.assertIsNone(reference.compare(Counts(game)))
                signature = []
                for r in range(1, q+3):
                    pair = []
                    for start in (0, 1):
                        w = alternating(start, 2*r-1)
                        value = game.price(w)
                        pair.append(value)
                        for fixed in (False, True):
                            model = game.model(fixed)
                            self.assertEqual(independent(w, model), model['price_scale']*value)
                    if r <= q:
                        self.assertEqual(pair[0]-pair[1], 2 if switches[r-1] == '1' else -2)
                        signature.append(tuple(pair))
                    else:
                        self.assertEqual(pair[0], pair[1])
                signatures.add(tuple(signature))
            self.assertEqual(len(signatures), 2**q)

    def test_signed_machine(self):
        for bits in ['0', '1', '00', '01']:
            game = Hidden(bits)
            machine = Machine(*game.samples())
            self.assertIsNone(Counts(machine).compare(Counts(game)))
            for start in (0, 1):
                for n in range(1, 12, 2):
                    w = alternating(start, n)
                    self.assertEqual(machine.price(w), game.price(w))

    def test_exact_thresholds(self):
        # One level has competing minima. Counting samples would overcount.
        windows = [[(2, 0), (1, 1), (0, 2)], [(0, 1)], [(0, 3)]]
        rates, rail = [1, 1], Q(5, 2)
        machine = Machine(windows, rates, rail)
        want = Counter()
        for n in (1, 3, 5, 7):
            for word in product(range(3), repeat=n):
                if all(i != j for i, j in zip(word, word[1:])):
                    cost = (n+2)*rail+tour(word, windows, rates)
                    if cost <= 27:
                        want[cost] += 1
        self.assertEqual(dict(Counts(machine).births(27)), want)
        self.assertEqual(want[3*rail+4], 1)

    def test_missing_tails_and_multiplicities(self):
        a = Counts(Machine([[(1,)]], [1], 1))
        b = Counts(Machine([[(1,)], [(3,)]], [1], 1))
        c = Counts(Machine([[(1, 0)], [(0, 1)]], [1, 1], 1))
        self.assertEqual(a.compare(b), (9, 0, 1))
        self.assertEqual(b.compare(a), (9, 1, 0))
        self.assertEqual(b.compare(c), (5, 1, 2))
        self.assertEqual(Counts(Hidden('0')).compare(Counts(Hidden('11'))), (11, 1, 0))


if __name__ == '__main__':
    unittest.main()
