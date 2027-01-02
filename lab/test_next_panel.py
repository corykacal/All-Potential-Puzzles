"""Finite checks on the first-letter retraction in research/universal/next_panel.md.

Use C2 * F4, with 0 for the involution and signed 1..4 for the free letters.
The involution acts by negation. Expand gx + x = 0 into four equations.
For the orbit checks use disjoint pairs of letters in F8. Evaluate
translated marks by free reduction before comparing with tree paths.
"""
from itertools import product
from math import gcd, lcm
import unittest


def reduce_word(word):
    reduced = []
    for a in word:
        if reduced and reduced[-1] == -a:
            reduced.pop()
        else:
            reduced.append(a)
    return tuple(reduced)


# Each entry is (name of variable, coefficient as a word).
EQUATIONS = (
    (('a1', ()), ('x', (0,)), ('c1', ())),
    (('a2', ()), ('base', (0,)), ('c1', ())),
    (('a2', ()), ('x', ()), ('c2', ())),
    (('a1', ()), ('base', ()), ('c2', ())),
)
VALUE = {'a1': 0, 'a2': -1, 'x': 1, 'base': 0, 'c1': -1, 'c2': 0}


def column(z, a):
    """Plus column in the integer target. All minus columns map to zero."""
    z = reduce_word(z)
    start = int(bool(z) and z[0] == 0)
    if len(z) == start or z[start] < 0:
        return 0
    var, coeff = EQUATIONS[z[start]-1][a]
    return (-1)**(start+len(coeff))*VALUE[var]


def stabilizers():
    for a, entries in enumerate(zip(*EQUATIONS)):
        for (i, (x, g)), (j, (y, h)) in product(enumerate(entries, 1), repeat=2):
            if x == y and i != j:
                yield a, (-i,)+g+tuple(-v for v in h[::-1])+(j,)


# The chosen occurrences of B_x and B_* have free letters 2j-1 and
# 2j respectively. No other occurrence appears in the tested words.
def expand_probes(word):
    for letter in word:
        target = 2 * abs(letter)
        source = target - 1
        yield from ((-target, source) if letter > 0 else (-source, target))


def inverse(word):
    return tuple(-letter for letter in reversed(word))


def probe_column(n, a, b):
    """Evaluate rho(t_fn a^-1 b sigma). Return generator index or zero."""
    z = reduce_word((2*n,) + tuple(expand_probes(inverse(a) + b)))
    if not z or z[0] < 0 or z[0] % 2 == 0:
        return 0
    return (z[0] + 1) // 2


def words(rank, depth):
    letters = tuple(i for i in range(-rank, rank+1) if i)
    for n in range(depth+1):
        yield from product(letters, repeat=n)


def tree_path(word):
    """Positive edge (a,j) goes from a to a w_j. Return signed traversals."""
    path = {}
    vertex = ()
    for letter in reduce_word(word):
        after = vertex + (letter,)
        start = vertex if letter > 0 else after
        path[start, abs(letter)] = 1 if letter > 0 else -1
        vertex = after
    return path


def coordinate_order(m, coefficient):
    """Use zero for infinite order and one for the identity."""
    return m // gcd(m, coefficient) if coefficient else 1


class NextPanel(unittest.TestCase):
    def test_translates(self):
        rels = tuple(stabilizers())
        self.assertEqual(len(rels), 12)
        count = 0
        for n in range(5):
            for z in product(range(-4, 5), repeat=n):
                if z != reduce_word(z):
                    continue
                count += 1
                values = [column(z, a) for a in range(3)]
                self.assertEqual(values[0]+values[1], values[2])
                for a, h in rels:
                    self.assertEqual(column(z+h, a), values[a], (z, h))
                for a in range(3):
                    self.assertEqual(column((0,)+z, a), -values[a])
        self.assertEqual(count, 1+9*(1+8+64+512))

    def test_marks(self):
        for i, entries in enumerate(EQUATIONS, 1):
            for a, (v, coeff) in enumerate(entries):
                self.assertEqual(column(tuple(-x for x in coeff[::-1])+(i,), a), VALUE[v])
        self.assertEqual(column((0, 1), 1)-column((0, 2), 1), 1)
        self.assertEqual(column((0, 1), 1) % 7, 1)
        self.assertEqual(column((1,), 1) % 7, 6)

    def test_probe_matrix(self):
        # Keep all generator values formal. Check the whole matrix of
        # probes against translated signed differences, including both
        # reverse traversals and cancellations in the surrounding words.
        vertices = [v for v in words(4, 2) if v == reduce_word(v)]
        self.assertEqual(len(vertices), 65)
        edges = list(product(vertices, range(1, 5)))
        for a, n in edges:
            # A translated detector can be nonzero on sigma itself.
            # It is the difference between endpoint values that matters.
            for v in vertices:
                first = reduce_word(inverse(a) + v)[:1]
                self.assertEqual(probe_column(n, a, v), n if first == (n,) else 0)
            for b, j in edges:
                before = probe_column(n, a, b)
                after = probe_column(n, a, b + (j,))
                if (a, n) == (b, j):
                    self.assertEqual((before, after), (0, n))
                else:
                    self.assertEqual(before, after, (a, n, b, j))

    def test_orbit_orders(self):
        orders = (None, 1, 2, 3, 0)
        seen = set()
        total = 0
        for word in words(4, 4):
            total += 1
            path = tree_path(word)
            self.assertEqual(len(path), len(reduce_word(word)))
            measured = 1
            for (a, n), sign in path.items():
                origin = probe_column(n, a, ())
                end = probe_column(n, a, word)
                self.assertIn(origin, (0, n))
                self.assertIn(end, (0, n))
                coefficient = int(end == n) - int(origin == n)
                self.assertEqual(coefficient, sign, (a, n, word))
                measured = lcm(measured, coordinate_order(orders[n], coefficient))
            predicted = lcm(*(orders[abs(j)] for j in reduce_word(word)))
            self.assertEqual(measured, predicted, word)
            seen.add(measured)
        self.assertEqual(total, 4681)
        self.assertEqual(seen, {0, 1, 2, 3, 6})

    def test_stabilizer_is_not_a_normal_closure(self):
        # Index 1 fixes the mark. Index 2 changes it by order two.
        # Conjugating the first by the second need not fix the mark.
        self.assertEqual(probe_column(2, (), (1,)), 0)
        self.assertEqual(probe_column(2, (), (2, 1, -2)), 2)
        self.assertEqual(probe_column(2, (), (2, 2)), 2)
        self.assertEqual(probe_column(2, (), (2, -2)), 0)
        self.assertEqual(probe_column(2, (-2,), ()), 2)

    def test_dependent_source(self):
        # In Z/6 the second and fourth source generators coincide.
        # Keep separate occurrences and include a reversed and a
        # translated edge. Test c*sigma plus four edge coefficients.
        values = (0, 0, 3, 2, 3)
        edges = (((), 2), ((), 4), ((-3,), 3), ((4,), 2))
        orders = (2, 2, 3, 2)
        for coefficients in product(range(6), repeat=len(edges)):
            for c in (-1, 0, 1):
                terms = [(c, ())]
                for k, (b, j) in zip(coefficients, edges):
                    terms.extend(((k, b + (j,)), (-k, b)))
                epsilon = sum(k for k, _ in terms)
                measured = []
                for a, n in edges:
                    total = sum(k * values[probe_column(n, a, v)] for k, v in terms)
                    measured.append(total % 6)
                predicted = c == 0 and all(k % m == 0 for k, m in zip(coefficients, orders))
                self.assertEqual(epsilon == 0 and not any(measured), predicted,
                                 (c, coefficients, measured))


if __name__ == '__main__':
    unittest.main()
