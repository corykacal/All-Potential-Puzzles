"""Checks for the classes of moves and for the networks of research/universal/kinds_of_moves.md."""
import random
import unittest
from itertools import combinations, product

if __package__:
    from . import kinds_of_moves as k
else:
    import kinds_of_moves as k


def random_puzzle(rng, positions, buttons, blocked=0.3, stay=True):
    rows = []
    for _ in range(buttons):
        row = []
        for p in range(positions):
            q = None if rng.random() < blocked else rng.randrange(positions)
            row.append(None if q == p and not stay else q)
        rows.append(row)
    return positions, rows


class Kinds(unittest.TestCase):
    def test_named_moves(self):
        for name, move in k.SMALLEST:
            self.assertEqual(k.kind([move]), name)

    def test_census_of_three_switches(self):
        count = k.census(3)
        self.assertEqual(sum(count.values()), 40320)
        self.assertEqual(count['Toffoli'], 37980)
        self.assertEqual(count['C_3'], 36)
        self.assertEqual(count['Fredkin'], 30)
        linear = sum(v for name, v in count.items() if name in k.NAMES[:13])
        self.assertEqual(linear, 8 * 168)

    def test_smallest_sizes(self):
        # three pieces have no move in the classes T4, F4 and their extensions
        for n in (1, 2, 3):
            self.assertFalse(any(name.startswith(('T', 'F4')) and name != 'Toffoli'
                                 for name in k.census(n)))
        # up to five pieces every orthogonal map that keeps the count modulo 4 only swaps pieces
        for n in range(1, 6):
            for cols in k.orthogonal(n, (1, 5)):
                self.assertTrue(all(k.ones(c) == 1 for c in cols))
        self.assertTrue(any(k.ones(c) == 5 for cols in k.orthogonal(6, (1, 5)) for c in cols))

    def test_composition_stays_in_the_class(self):
        rng = random.Random(1)
        for name, move in k.SMALLEST:
            n = k.size_of(move) + 1
            place = k.times(move, [0, 1])
            for _ in range(5):
                order = list(range(n))
                rng.shuffle(order)
                swap = [sum((x >> i & 1) << order[i] for i in range(n)) for x in range(1 << n)]
                both = [place[swap[place[x]]] for x in range(1 << n)]
                self.assertIn(k.kind([both, move]), (name,))

    def test_three_alike(self):
        # exactly k families, the counts modulo k, as soon as there are 2k - 1 pieces
        for size in (3, 4):
            for n in range(2 * size - 1, 2 * size + 2):
                groups = k.families(k.C(size), n)
                self.assertEqual(len(groups), size)
                for g in groups:
                    self.assertEqual(len({k.ones(x) % size for x in g}), 1)
            self.assertGreater(len(k.families(k.C(size), 2 * size - 2)), size)

    def test_other_families(self):
        for n in (5, 6, 7):
            full = (1 << n) - 1
            four = k.families(k.F(4), n)
            self.assertEqual(sorted({k.ones(x) % 4 for x in g} == {k.ones(g[0]) % 4} for g in four),
                             [True] * 4)
            t4 = sorted(k.families(k.T(4), n), key=len)
            self.assertEqual([len(g) for g in t4[:2]], [1, 1])
            self.assertEqual({t4[0][0], t4[1][0]}, {0, full})
            self.assertEqual(len(t4), 4)
        self.assertEqual(len(k.families(k.T(6), 7)), 6)


class Networks(unittest.TestCase):
    def test_coins(self):
        rng = random.Random(2)
        for _ in range(60):
            puzzle = random_puzzle(rng, rng.randint(1, 8), rng.randint(1, 3), stay=rng.random() < .5)
            m = k.Coins(puzzle)
            if m.coins > 8:
                continue
            starts = [(p, s) for s in range(1 << m.coins) for p in [m.read(s)] if p < puzzle[0]]
            self.assertEqual({p for p, _ in starts}, set(range(puzzle[0])))
            self.assertTrue(k.faithful(puzzle, m, starts, lambda s, t: k.ones(s ^ t) == 1))

    def test_levers(self):
        rng = random.Random(3)
        for _ in range(60):
            n = rng.randint(2, 6)
            pairs = list(combinations(range(n), 2))
            passages = rng.sample(pairs, rng.randint(1, min(len(pairs), 9)))
            legal = k.levers(passages)
            reached = set(legal.values())
            for s in range(1 << len(passages)):
                p = k.lever_rule(passages, 0, s, n)
                # the rule and the play agree on every setting of the start's own group
                if s in legal:
                    self.assertEqual(p, legal[s])
                elif p is not None:
                    self.assertNotIn(p, reached)
                if p is None:
                    continue
                moves = []
                for i in range(len(passages)):
                    q = k.lever_rule(passages, 0, s ^ 1 << i, n)
                    if q is not None:
                        self.assertEqual({p, q}, set(passages[i]))
                        moves.append(q)
                self.assertEqual(sorted(moves),
                                 sorted(a + b - p for a, b in passages if p in (a, b)))

    def test_two_neighbours(self):
        rng = random.Random(4)
        for positions, buttons in ((2, 2), (3, 2), (4, 2), (3, 3)):
            for _ in range(3):
                puzzle = random_puzzle(rng, positions, buttons, blocked=0)
                m = k.TwoNeighbours(puzzle)
                starts = [(p, m.begin(p)) for p in range(positions)]
                self.assertTrue(k.faithful(puzzle, m, starts))
                self.assertEqual(m.most, 2)

    def test_fewest_coins(self):
        self.assertIsNone(k.fewest_coins(3, 2))
        self.assertIsNone(k.fewest_coins(5, 4))
        for p, c in ((2, 1), (3, 3), (4, 3)):
            self.assertTrue(k.good_names(k.fewest_coins(p, c), p))
        self.assertTrue(k.good_names(k.SIX_COINS, 5))
        self.assertEqual(set(k.SIX_COINS), set(range(5)))


if __name__ == '__main__':
    unittest.main()
