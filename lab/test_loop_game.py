"""Last Domino. Independent incidence, pricing and replay checks."""
from collections import Counter
from itertools import combinations
from math import lcm
import unittest

if __package__:
    from . import loop_game as g
else:
    import loop_game as g


def chain_boundary(chain):
    boundary = Counter()
    for (a, b, c), k in chain.items():
        boundary[a, b] += k
        boundary[b, c] += k
        boundary[a, c] -= k
    return {e: v for e, v in boundary.items() if v}


class LastDomino(unittest.TestCase):
    def test_independent_small_chains(self):
        for d, size, area, inserts in ((3, 17, 19, 6), (4, 19, 28, 9)):
            deck = g.deck(d)
            self.assertEqual(len(deck), size)
            self.assertNotIn(g.LAP[:3], deck)
            chain = g.boundary_solution(deck)
            self.assertEqual(lcm(*(q.denominator for q in chain.values())), d)
            self.assertEqual(chain_boundary(chain), {(0, 2): 1, (2, 3): 1, (0, 3): -1})
            score = g.check(deck, g.laps(d), g.strip(d))
            self.assertEqual(score[:3], (area, inserts, 3*d+1))
            self.assertEqual(score.uses, {f: abs(d*c) for f, c in chain.items()})
            self.assertEqual(set(score.uses), deck)
            for k in range(1, 3*d+1):
                if k % d:
                    with self.assertRaises(ValueError):
                        g.challenge(d, k)
                else:
                    cards, price, path = g.challenge(d, k)
                    self.assertEqual(price, area*k//d)
                    self.assertEqual(g.check(cards, g.laps(k), path()).cards, price)

    def test_missing_card_breaks_witness(self):
        for d in (3, 4):
            deck = g.deck(d)
            for card in deck:
                with self.assertRaises(ValueError):
                    g.check(deck-{card}, g.laps(d), g.strip(d))

    def test_bad_edits(self):
        deck = g.deck(3)
        with self.assertRaises(ValueError):
            g.check(deck, g.LAP, (g.LAP, (0, 2, 0), (0,)))
        for path in ((), ((0,),), (g.LAP,), (g.LAP, (0,)), (g.LAP, (2, 3, 0, 2))):
            with self.assertRaises(ValueError):
                g.check(deck, g.LAP, path)

    def test_two_decks(self):
        for k, expected in enumerate((0, 47, 66, 19, 28, 75, 38, 47, 56, 57)):
            cards, price, path = g.challenge("both", k)
            self.assertEqual(len(cards), 36)
            self.assertEqual(price, expected)
            score = g.check(cards, g.laps(k), path())
            self.assertEqual(score.cards, price)
            if k == 1:
                self.assertEqual(score.peak, 13)
                self.assertEqual(set(score.uses), cards)

    def test_identifying_other_symbols_breaks_formula(self):
        merged = g.deck(3) | g.deck(4)
        top = {f for f in g.supports(g.settings(True, True)) if len(f) == 3}
        self.assertTrue(merged < top)
        for cards, text, paid in (
                (merged, "0230 04230 014230 01230 031230 03230 030 0", 5),
                (top, "0230 07230 037230 03730 030 0", 3)):
            self.assertNotIn(g.LAP[:3], cards)
            apex = [z for z in range(8) if all(tuple(sorted((x, y, z))) in cards
                    for x, y in combinations(g.LAP[:3], 2))]
            self.assertEqual(bool(apex), paid == 3)
            states = (tuple(map(int, s)) for s in text.split())
            self.assertEqual(g.check(cards, g.LAP, states).cards, paid)

    def test_arithmetic_against_exhaustion(self):
        for a, p, b, q in ((3, 19, 4, 28), (4, 28, 1, 29), (3, 19, 1, 85),
                           (5, 0, 7, 3), (11, 4, 13, 0)):
            for k in range(51):
                bill, u, v = g.quote(k, a, p, b, q)
                self.assertEqual(a*u+b*v, k)
                opt = min(p*abs(j)+q*abs((k-a*j)//b)
                          for j in range(-100, 101) if (k-a*j) % b == 0)
                self.assertEqual(bill, opt)

    def test_exponential_extension(self):
        for h in range(1, 7):
            extras, route = g.extension(h)
            self.assertEqual(len(extras), 27*h+1)
            witness = g.check(extras, g.LAP, route())
            self.assertEqual(witness.cards, 28*2**h-27)
            self.assertEqual(witness.peak, 3*h+6)
            for i in range(h):
                layer, _ = g.double(i)
                self.assertEqual({witness.uses[f] for f in layer}, {2**i})
            if h <= 2:
                chain = g.boundary_solution(extras)
                self.assertEqual({f: abs(v) for f, v in chain.items()}, witness.uses)
            for d in (3, 4):
                for k in (1, d-1, d, d+1):
                    cards, price, run = g.challenge(d, k, h)
                    self.assertEqual(g.check(cards, g.laps(k), run()).cards, price)
                    if k == d:
                        self.assertEqual(price, g.AREA[d])
                    if k == 1:
                        self.assertEqual(price, witness.cards)


if __name__ == "__main__":
    unittest.main()
