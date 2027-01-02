"""Finite checks of research/travel/thread_bound.md. No solver or mesh output needed."""
from collections import Counter
from fractions import Fraction
from math import gcd
import unittest

if __package__:
    from .loop_space import attach
else:
    from loop_space import attach


def presentation(d, block=None):
    """Digit construction. Return generator count and signed relator lists."""
    if d < 3 or d % 2 == 0:
        raise ValueError("expected an odd order at least three")
    m = d.bit_length()-1
    if block is None:
        block = max(1, (m.bit_length()-1)//2)
    if not 1 <= block <= m:
        raise ValueError("invalid block length")
    base = 1 << block
    steps = {j: (1, j-1) for j in range(2, base)}
    digits = []
    x = d
    while x:
        digits.append(x % base)
        x //= base
    x = digits.pop()
    while digits:
        for _ in range(block):
            steps[2*x] = (x, x)
            x *= 2
        r = digits.pop()
        if r:
            steps[x+r] = (x, r)
            x += r
    # Drop table entries that do not lead to d.
    used = {d}
    for y in sorted(steps, reverse=True):
        if y in used:
            used.update(steps[y])
    ids = {y: j for j, y in enumerate(sorted(used), 1)}
    rels = [(ids[a], ids[b], -ids[y]) for y, (a, b) in steps.items() if y in used]
    return len(ids), rels + [(ids[d],)]


def ring(m, last=1):
    """A lap of order 2^m + last."""
    return m, [(i, i, -i-1) for i in range(1, m)] + [(m, m, last)]


def certificate(g, words):
    """Read branch charges and first homology from the actual simplex incidences."""
    faces = attach([()] * g, [((), w) for w in words])
    rims = Counter()
    parent = {f[0]: f[0] for f in faces if len(f) == 1}

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    # A spanning tree leaves a free cycle basis indexed by the other edges.
    chords = {}
    for e in sorted(f for f in faces if len(f) == 2):
        a, b = map(root, e)
        if a == b:
            chords[e] = len(chords)
        else:
            parent[a] = b

    rows = []
    for a, b, c in (f for f in faces if len(f) == 3):
        bd = {(a, b): 1, (b, c): 1, (a, c): -1}
        rims.update(bd.keys())
        rows.append({chords[e]: sign for e, sign in bd.items() if e in chords})
    if len(rows) != len(chords) or len({root(i) for i in parent}) != 1:
        raise AssertionError("unexpected cycle rank or disconnected example")
    # Integral unit pivots, enough for the chosen presentations.
    while len(rows) > 1:
        best = min((len(row), i, j) for i, row in enumerate(rows)
                   for j, x in row.items() if abs(x) == 1)
        _, i, j = best
        pivot = rows.pop(i)
        for row in rows:
            if j in row:
                factor = row[j] * pivot[j]
                for k, y in pivot.items():
                    row[k] = row.get(k, 0) - factor*y
                    if not row[k]:
                        del row[k]
    order, = rows[0].values()
    return {e: x for e, x in rims.items() if x > 2}, abs(order)


class ThreadBoundTests(unittest.TestCase):
    def test_cactus_rings(self):
        for m in range(1, 13):
            edges, d = certificate(*ring(m))
            self.assertEqual(d, 2**m + 1)
            self.assertEqual(list(edges.values()), [3] * (3*m))

    def test_mersenne_laps(self):
        for m in range(3, 13):
            edges, d = certificate(*ring(m, -1))
            self.assertEqual(d, 2**m - 1)
            self.assertEqual(list(edges.values()), [3] * (3*m))
        for m in (4, 8, 16, 32):
            orders = [2**(2**j) + 1 for j in range(m.bit_length()-1)]
            product = 1
            for order in orders:
                self.assertEqual(product, order-2)
                product *= order
            self.assertEqual(product, 2**m - 1)

    def test_odd_targets(self):
        for d in range(3, 100, 2):
            g, rels = presentation(d)
            edges, order = certificate(g, rels)
            self.assertEqual(order, d)
            self.assertEqual(sum(v-2 for v in edges.values()), 3*(g-2))
            self.assertTrue(all(max(e) <= 2*g for e in edges))
            self.assertGreaterEqual(g-2, d.bit_length()-1)

    def test_shared_paths(self):
        product, degree = 1, 0
        for k, p in enumerate((3, 5, 7, 11, 13, 17, 19, 23), 1):
            order = 2**p - 1
            self.assertEqual(gcd(product, order), 1)
            product *= order
            degree += p
            cost = 3*degree - 2*k
            self.assertEqual(3*(product.bit_length()-1) - cost, 2*k-3)

    def test_digit_chain(self):
        for d in (101, 255, 257, 1023, 4095, 12345, 65537):
            for block in range(1, 5):
                g, rels = presentation(d, block)
                values = {1: 1}
                for a, b, c in sorted(rels[:-1], key=lambda r: -r[-1]):
                    values[-c] = values[a] + values[b]
                self.assertEqual(values[rels[-1][0]], d)
                m = d.bit_length()-1
                self.assertLessEqual(g-1, m + m//block + 2**block)

    def test_integer_inequalities(self):
        for x in range(4, 10):
            for p in range(1, x+1):
                w = p if x <= 5 else p+2 if x == 6 else 2*p if x < 9 else 3*p
                self.assertLessEqual(w**30, Fraction(8, 3)**(10*x)
                                     * Fraction(2)**(6*(p-3)) * Fraction(8, 9)**15)
        self.assertLess(Fraction(10, 9)**30, Fraction(8, 3)**10)
        self.assertLess(Fraction(8, 7)**30, 2**6)
        self.assertGreater(Fraction(7, 6)**30, 2**6)


if __name__ == "__main__":
    unittest.main()
