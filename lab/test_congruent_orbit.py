"""Compile one translated simplex per label and replay exact crossing prices."""
from fractions import Fraction as Q
import unittest

if __package__:
    from .convex_words import Gate
    from .orbit_gate import Orbit, S, A, D, example
else:
    from convex_words import Gate
    from orbit_gate import Orbit, S, A, D, example


def plus(*vectors):
    return tuple(map(sum, zip(*vectors, strict=True)))


def affine_rank(points):
    """Independent rank check on the homogeneous coordinates."""
    basis = {}
    for point in points:
        row = list(map(Q, (*point, 1)))
        for j in sorted(basis):
            if row[j]:
                row = [x-row[j]*y for x, y in zip(row, basis[j])]
        pivot = next((j for j, x in enumerate(row) if x), None)
        if pivot is not None:
            basis[pivot] = [x/row[pivot] for x in row]
    return len(basis)-1


B = 2


def compile_translations(orbit, raised=False):
    """The template depends on the matrices, output and cut, never on the input."""
    n, d, m = orbit.n, orbit.dimension, len(orbit.letters)
    L = 4*orbit.base+7
    reference = Orbit(orbit.matrices, [Q(1, n)]*n, orbit.f, orbit.cut)
    shape, anchors, translations = [], [], []
    for i in orbit.letters:
        offset = tuple(L if j >= d-m and j != d-m+i else 0 for j in range(d))
        vertices = reference.vertices(i, solid=False)
        anchors.append(plus(vertices[0], offset))
        shape.extend(plus(v, offset) for v in vertices)
        at = orbit.pose(i, orbit.zero, raised)
        translations.append(tuple(B+2*L*int(j == d-m+i)+v-u
                                  for j, (v, u) in enumerate(zip(at, vertices[0]))))
    q = tuple(sum(col)/m for col in zip(*anchors))
    # Keep the private coordinates except S and the incoming blocks
    # D->A, A->X_b, X_0->D as pivots of the original faces.
    pivots = set(range(d-m+1, d))
    for p, (i, j) in enumerate(orbit.ports):
        if (i, j) in [(D, A), (3, D)] or i == A:
            pivots.update(range(n*p, n*(p+1)))
    for j in range(d):
        if j not in pivots:
            shape.append(plus(q, tuple(int(k == j) for k in range(d))))
    return shape, translations, L


class CongruentTest(unittest.TestCase):
    def test_fixed_dimensions(self):
        # Small explicit cyclic mixtures test dimensions, not PFA undecidability.
        for k, n, d in [(2, 28, 174), (6, 7, 108)]:
            matrices = [[[Q(int(j == (i+b+1) % n), 2)+Q(1, 2*n) for j in range(n)]
                         for i in range(n)] for b in range(k)]
            unit = [1]+[0]*(n-1)
            game = Orbit(matrices, unit, unit, Q(1, n))
            shape, moves, _ = compile_translations(game)
            self.assertEqual((len(moves), len(shape), affine_rank(shape)), (k+3, d+1, d))

    def test_shape_is_fixed(self):
        game = example()
        template, shifts, _ = compile_translations(game)
        self.assertEqual(len(template), game.dimension+1)
        self.assertEqual(affine_rank(template), game.dimension)
        other = Orbit(game.matrices, [Q(1, 3), Q(2, 3)], game.f, game.cut)
        second, moves, _ = compile_translations(other, True)
        self.assertEqual(template, second)
        self.assertEqual(shifts[1:], moves[1:])
        self.assertNotEqual(shifts[S], moves[S])
        self.assertEqual(sum(shifts[S]), sum(moves[S]))

    def test_common_shape(self):
        game = Orbit([[[1]]], [1], [1], Q(1, 2))
        d = game.dimension
        trials = [(S,), (S, D, S), (S, A, 3, D, S)]
        costs = {}
        for raised in (False, True):
            template, moves, L = compile_translations(game, raised)
            self.assertEqual(len(template), d+1)
            self.assertEqual(affine_rank(template), d)
            translated = [[plus(v, t) for v in template] for t in moves]
            enlarged = Gate(translated, [[1]*d], [1])
            for w in trials:
                bill = enlarged.solve([i+1 for i in w])['costs'][0]
                costs[raised, w] = bill
                self.assertEqual(bill-game.price(w, raised),
                                 2*L*(len(w)+len(moves))+2*B*d)
        for w in trials:
            self.assertEqual(costs[False, w]-costs[True, w],
                             Q(1, 4096) if len(w) == 5 else 0)


if __name__ == '__main__':
    unittest.main()
