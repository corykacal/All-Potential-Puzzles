"""Independent product and translated-vertex checks of the 114-slider decoder."""
from fractions import Fraction as Q
from itertools import product
import unittest

if __package__:
    from .signed_orbit import S, D, Decoder, EPS, SHIFT, demo, word
    from .test_congruent_orbit import affine_rank
    from .orbit_gate import spell
else:
    from signed_orbit import S, D, Decoder, EPS, SHIFT, demo, word
    from test_congruent_orbit import affine_rank
    from orbit_gate import spell


class DecoderTests(unittest.TestCase):
    def test_fixed_shape(self):
        g = demo()
        other = Decoder(g.matrices, g.pi, [1, 0, 0, 0, 0, 0])
        shape, L = g.template()
        self.assertEqual((len(shape), affine_rank(shape)), (115, 114))
        self.assertEqual((shape, L), other.template())
        for i in g.labels:
            before, after = g.translation(i, L), g.translation(i, L, True)
            self.assertEqual(sum(before), sum(after))
            self.assertEqual(before != other.translation(i, L), i == S)
            self.assertEqual(sum(abs(a-b) for a, b in zip(before, after)),
                             2*SHIFT if i == S else 0)

    def test_signal(self):
        g = demo()
        for length in (1, 2, 3):
            for symbols in product(range(5), repeat=length):
                # Direct stochastic evolution on the symbol stream.
                a = g.pi
                for b in symbols:
                    a = [sum(x*p for x, p in zip(a, column))
                         for column in zip(*g.matrices[b])]
                expected = sum(x*y for x, y in zip(a, g.s))
                seq = word(symbols)
                j = len(seq)-2 if seq[-1] == S else len(seq)-3
                self.assertEqual(seq[j:j+2], (D, S))
                final = g.optimal(seq)[j]
                self.assertEqual(sum(x*p for x, p in zip(final, g.pi)), expected*EPS**j)
                if length <= 2:
                    gap = 2*EPS**(j+1)*max(expected, 0)
                    self.assertEqual(g.price(seq, 1125)-g.price(seq, 1125, True), gap)
                    self.assertEqual(g.price(seq[::-1], 1125), g.price(seq, 1125))

    def test_incomplete(self):
        g = demo()
        for bits in ('1', '11', '111', '10', '1100'):
            seq = spell(bits)
            self.assertEqual(g.price(seq, 1125), g.price(seq, 1125, True))
        self.assertEqual(g.price(word([0]), 1125)-g.price(word([0]), 1125, True),
                         Q(5, 25769803776))

    def test_vertices_and_trip(self):
        # Build the optimizing points with explicit barycentric weights on the
        # exported template. Check both source positions and a two-input sink.
        g = demo()
        shape, L = g.template()
        for seq in [word([0]), word([4]), (S, 1, 3, D, 4, 1, S), (S, D, 3, 1, S)]:
            for raised in (False, True):
                path = [(0,)*g.dim]
                for label, x in zip(seq, g.optimal(seq)):
                    start = sum(d+1 for d in g.sizes[:label])
                    masses = [Q(u+1, 2*len(x)) for u in x]
                    coeff = [1-sum(masses)]+masses
                    self.assertGreaterEqual(min(coeff), 0)
                    vertices = shape[start:start+len(coeff)]
                    shift = g.translation(label, L, raised)
                    pose = tuple(t+sum(p*v for p, v in zip(coeff, col))
                                 for t, col in zip(shift, zip(*vertices)))
                    self.assertGreater(min(pose), 0)
                    path.append(pose)
                path.append(path[0])
                cost = len(seq)+2+sum(abs(a-b) for p, q in zip(path, path[1:])
                                      for a, b in zip(p, q))
                self.assertEqual(cost, g.price(seq, L, raised))


if __name__ == '__main__':
    unittest.main()
