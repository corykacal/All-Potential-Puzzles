"""Independent LP, spelling, backward-route, and full-dimensional vertex tests."""
from fractions import Fraction as Q
from itertools import product
import unittest

if __package__:
    from .convex_words import Gate
    from .orbit_gate import Orbit, S, A, D, ALPHA, example, spell
    from .test_box_readings import rank, words
else:
    from convex_words import Gate
    from orbit_gate import Orbit, S, A, D, ALPHA, example, spell
    from test_box_readings import rank, words


def pattern_gap(g, word):
    """Scan complete source-to-test substrings in both directions."""
    total = Q(0)
    for direction in (word, word[::-1]):
        for i, label in enumerate(direction):
            if label != S:
                continue
            distribution = g.pi
            pos = i+1
            while pos+3 < len(word):
                a, x, d = direction[pos:pos+3]
                if a != A or x < 3 or d != D:
                    break
                distribution = tuple(sum(t*c for t, c in zip(distribution, col))
                                     for col in zip(*g.matrices[x-3]))
                pos += 3
                if direction[pos] == S:
                    excess = sum(x*y for x, y in zip(distribution, g.f))-g.cut
                    total += 2*ALPHA**(pos-i)*max(excess, 0)
                    break
    return total


def lp(g, word, flag, solid=False):
    letters = sorted(set(word))
    model = Gate([g.vertices(a, flag, solid) for a in letters], [[1]*g.dimension], [1])
    return model.solve(tuple(letters.index(a)+1 for a in word))['costs'][0]


def mixed():
    return Orbit([[[Q(3, 4), Q(1, 4)], [Q(1, 2), Q(1, 2)]],
                  [[0, 1], [Q(1, 4), Q(3, 4)]]],
                 [Q(1, 3), Q(2, 3)], [0, 1], Q(1, 2))


class OrbitTest(unittest.TestCase):
    def test_malformed(self):
        g = mixed()
        for n in (1, 3, 5):
            for w in words(5, n):
                self.assertEqual(g.price(w)-g.price(w, True), pattern_gap(g, w), w)

    def test_products(self):
        g = mixed()
        for n in range(1, 6):
            for bits in product('01', repeat=n):
                w = spell(''.join(bits), repeats=2)
                for seq in [w, w[::-1], (D, S, A)+w+(D,)]:
                    self.assertEqual(g.price(seq)-g.price(seq, True), pattern_gap(g, seq))

    def test_simplex(self):
        g = example()
        for a in g.letters:
            v = g.vertices(a)
            self.assertEqual(len(v), g.dimension+1)
            self.assertEqual(rank([[x-y for x, y in zip(p, v[0])] for p in v[1:]]), g.dimension)
            for p, q in zip(v, g.vertices(a, True)):
                self.assertGreater(p[-len(g.letters)+a], 1)
                shift = [x-y for x, y in zip(q, p)]
                target = [0]*g.dimension
                if a == S:
                    target[-len(g.letters)-1] = ALPHA
                    target[-len(g.letters)] = -ALPHA
                self.assertEqual(shift, target)

    def test_lp(self):
        g = mixed()
        for w in (spell("1"), (D, 3, D, S, D), (S, A, S, D, 4), (3, D, 4)):
            for flag in (False, True):
                self.assertEqual(lp(g, w, flag), g.price(w, flag))
        # Test the thickened geometry in a small exact LP too.
        one = Orbit([[[1]]], [1], [1], Q(1, 2))
        for flag in (False, True):
            w = spell("0")
            self.assertEqual(lp(one, w, flag, True), one.price(w, flag))

    def test_repeat(self):
        g = example()
        for n in [1, 2, 7]:
            w = spell("1", n)
            self.assertEqual(g.price(w)-g.price(w, True), Q(n, 4096))
        with self.assertRaises(ValueError):
            g.price((0, 0, 1))
        with self.assertRaises(ValueError):
            Orbit([[[Q(1, 3)]]], [1], [0], Q(1, 2))


if __name__ == "__main__":
    unittest.main()
