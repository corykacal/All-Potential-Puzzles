"""Exact finite checks for the geared sleeves in research/boards/interface_play.md."""

from fractions import Fraction
from itertools import combinations, product
from math import prod
import unittest


def cycle(signs):
    """One row per sleeve, output minus input phase, in turns."""
    n = len(signs)
    return tuple(tuple(int(j == (i + 1) % n) - 2 * s * int(j == i)
                       for j in range(n)) for i, s in enumerate(signs))


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**j * a * determinant(tuple(r[:j] + r[j+1:] for r in rows[1:]))
               for j, a in enumerate(rows[0]) if a)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[i-2] * b[i-1] - a[i-1] * b[i-2] for i in range(3))


def cube_faces(rows, lifts, tolerance):
    """Find nonempty lifted cells and their upper faces by rational vertices.

    X = 25 times the latched phase. Intersect 0 <= X <= 25 with
    -tolerance <= row.X + 25*lift <= tolerance. This includes tangencies.
    """
    inequalities = []
    for i in range(3):
        axis = tuple(int(i == j) for j in range(3))
        inequalities.extend(((axis, 25), (tuple(-x for x in axis), 0)))
    for row, lift in zip(rows, lifts):
        for sign in (-1, 1):
            inequalities.append((tuple(sign*x for x in row), tolerance-sign*25*lift))
    touched = set()
    feasible = False
    for (a, p), (b, q), (c, r) in combinations(inequalities, 3):
        bc = cross(b, c)
        den = dot(a, bc)
        if not den:
            continue
        num = tuple(p*x + q*y + r*z for x, y, z in zip(bc, cross(c, a), cross(a, b)))
        if den < 0:
            den, num = -den, tuple(-x for x in num)
        if all(dot(normal, num) <= cap * den for normal, cap in inequalities):
            feasible = True
            touched.update(j for j, x in enumerate(num) if x == 25 * den)
    return touched if feasible else None


def count_cells(rows, tolerance):
    """Glue the opposing dial faces without assuming a determinant formula."""
    assert 0 <= tolerance < 25
    bounds = [range(-sum(max(0, x) for x in r), 1-sum(min(0, x) for x in r))
              for r in rows]
    edges = {}
    for lifts in product(*bounds):
        faces = cube_faces(rows, lifts, tolerance)
        if faces is not None:
            edges[lifts] = {tuple(h + row[j] for h, row in zip(lifts, rows))
                            for j in faces}
    for a, adjacent in list(edges.items()):
        for b in tuple(adjacent):
            edges[b].add(a)
    remaining, components = set(edges), 0
    while remaining:
        stack = [remaining.pop()]
        components += 1
        while stack:
            new = edges[stack.pop()] & remaining
            remaining.difference_update(new)
            stack.extend(new)
    return components


class InterfacePlay(unittest.TestCase):
    def test_cuts_and_wraps(self):
        # Half-widths 0.26 + 0.26. Then allow a further 0.20 turn per sleeve.
        for s, expected in ((1, 7), (-1, 9)):
            for k in range(4):
                for rows in combinations(cycle((1, 1, s)), k):
                    for tolerance in (13, 18):
                        self.assertEqual(count_cells(rows, tolerance),
                                         expected if k == 3 else 1)

    def test_all_small_sign_patterns(self):
        for n in range(2, 8):
            for signs in product((-1, 1), repeat=n):
                rows = cycle(signs)
                self.assertEqual(abs(determinant(rows)), 2**n - prod(signs))
                for mask in range(1 << n):
                    selected = tuple(i for i in range(n) if mask >> i & 1)
                    if len(selected) == n:
                        continue
                    heads = tuple((i+1) % n for i in selected)
                    minor = tuple(tuple(rows[i][j] for j in heads) for i in selected)
                    self.assertEqual(abs(determinant(minor)), 1)

    def test_same_price_everywhere_on_grid(self):
        # One hundred ticks per dial. A straight stroke has the same entry and exit.
        for a, b in product(range(100), repeat=2):
            for s in (-1, 1):
                separation = (b-2*s*a+50) % 100 - 50
                mid = 2*s*a + separation//2
                self.assertLessEqual(abs((mid-2*s*a+50) % 100 - 50), 26)
                self.assertLessEqual(abs((mid-b+50) % 100 - 50), 26)

    def test_marked_solutions(self):
        for s, modulus in ((1, 7), (-1, 9)):
            rows = cycle((1, 1, s))
            for omitted, lifts in enumerate(((8*s, 2, 4), (8*s, 16*s, 4), (1, 2, 4))):
                self.assertEqual(tuple(v % modulus for v in lifts), (1, 2, 4))
                for i, row in enumerate(rows):
                    if i != omitted:
                        # This coefficient vanishes for the entire linear motion.
                        self.assertEqual(dot(row, lifts), 0)
            seen = set()
            for j in range(modulus):
                phase = tuple(Fraction(j*2**i, modulus) % 1 for i in range(3))
                lifted = tuple(-dot(row, phase) for row in rows)
                self.assertTrue(all(v.denominator == 1 for v in lifted))
                seen.add(dot((4*s, 2*s, 1), lifted) % modulus)
            self.assertEqual(seen, set(range(modulus)))

    def test_reverse_pair_budget(self):
        # Two sleeves with opposite rows. Jensen gives a straight minimum at D1=D2.
        # Use hundredths of a millimeter squared and integer arithmetic.
        for price, expected in ((79, 0), (80, 3), (98, 3), (99, 5), (130, 5)):
            count = sum(4*400**2 + (600*max(0, 25*abs(h)-26)//25)**2 <= (10*price)**2
                        for h in range(-8, 9))
            self.assertEqual(count, expected)


if __name__ == "__main__":
    unittest.main()
