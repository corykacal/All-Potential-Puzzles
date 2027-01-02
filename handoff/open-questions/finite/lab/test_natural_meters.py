"""Checks for research/spaces/natural_meters.md."""
import itertools
import os
import re
import sys
import unittest

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import natural_meters as nm  # noqa: E402


def read(text):
    """The complex with the given largest sets, as in {12,3}."""
    K = 0
    for part in text.strip("{}").split(","):
        f = sum(1 << (int(c) - 1) for c in part)
        K |= sum(1 << (g - 1) for g in range(1, f + 1) if g & f == g)
    return K


# For three labels seven pairs, and for four labels twenty-two.
SEVEN = [("{1,2}", "{13}"), ("{13}", "{1,23}"), ("{23}", "{2,13}"), ("{1,2}", "{23}"),
         ("{2,3}", "{12}"), ("{12}", "{2,13}"), ("{1,3}", "{12}")]
TWENTY_TWO = [
    ("{1,2}", "{134}"), ("{1,3}", "{124}"), ("{1,4}", "{123}"), ("{1,4}", "{234}"),
    ("{2,4}", "{134}"), ("{3,4}", "{124}"), ("{12}", "{23,14}"), ("{12}", "{13,24}"),
    ("{12}", "{1,234}"), ("{13}", "{23,14}"), ("{13}", "{12,34}"), ("{13}", "{1,234}"),
    ("{23}", "{13,24}"), ("{23}", "{12,34}"), ("{14}", "{13,24}"), ("{14}", "{12,34}"),
    ("{24}", "{23,14}"), ("{24}", "{12,34}"), ("{24}", "{4,123}"), ("{34}", "{23,14}"),
    ("{34}", "{13,24}"), ("{34}", "{4,123}")]


def count_covers(pairs, k):
    """Number of k-tuples of excludable sets of pairs covering all pairs.

    A second method for nm.assign. Every subset of the pairs is tested for
    cycles by stripping pairs without a successor. Inclusion and exclusion over
    all subsets then counts the covers, modulo three primes whose product
    exceeds the largest possible count.
    """
    m = len(pairs)
    S = np.arange(1 << m, dtype=np.uint32)
    arc = [sum(1 << j for j in range(m) if j != i and nm.inside(pairs[i][0], pairs[j][1]))
           for i in range(m)]
    T = S.copy()
    while True:
        U = T.copy()
        for i in range(m):
            U &= ~(((T & np.uint32(arc[i])) == 0).astype(np.uint32) << np.uint32(i))
        if (U == T).all():
            break
        T = U
    subsets = (T == 0).astype(np.int64)
    sign = np.ones(1 << m, dtype=np.int64)
    for i in range(m):
        cube = subsets.reshape(-1, 2, 1 << i)
        cube[:, 1, :] += cube[:, 0, :]
        sign.reshape(-1, 2, 1 << i)[:, 0, :] *= -1
    primes = (2147483647, 2147483629, 2147483587)
    assert m * k < 92
    out = []
    for p in primes:
        power = np.ones(1 << m, dtype=np.int64)
        for _ in range(k):
            power = power * subsets % p
        out.append(int((power * sign).sum()) % p)
    return out


class Exclusions(unittest.TestCase):
    def test_three_labels(self):
        bad = nm.excluded(3)
        pairs = [(read(a), read(b)) for a, b in SEVEN]
        self.assertTrue(set(pairs) <= bad)
        for a, b in zip(pairs, pairs[1:] + pairs[:1]):
            self.assertTrue(nm.inside(a[0], b[1]) and nm.inside(b[0], a[1]))
        self.assertIsNone(nm.assign(pairs, 2))
        self.assertEqual(count_covers(pairs, 2), [0, 0, 0])
        self.assertIsNotNone(nm.assign(nm.extreme(3, bad), 3))

    def test_four_labels(self):
        bad = nm.excluded(4)
        self.assertEqual((len(nm.complexes(4)), len(bad)), (167, 17757))
        top = nm.extreme(4, bad)
        self.assertEqual(len(top), 77)
        pairs = [(read(a), read(b)) for a, b in TWENTY_TWO]
        self.assertTrue(set(pairs) <= set(top))
        self.assertIsNone(nm.assign(pairs, 4))
        self.assertEqual(count_covers(pairs, 4), [0, 0, 0])
        self.assertNotEqual(count_covers(pairs[1:], 4), [0, 0, 0])
        self.assertIsNotNone(nm.assign(top, 5))

    def test_other_primes(self):
        bad = nm.excluded(4)
        for p in (3, 10007):
            self.assertEqual(nm.excluded(4, p), bad)


class FiveOrders(unittest.TestCase):
    def setUp(self):
        with open(os.path.join(HERE, "..", "proofs", "FiveOrders.lean")) as file:
            text = file.read()
        body = text[text.index("def table"):text.index("/-- Every limit of the first row")]
        self.table = {row[0]: row[1:] for row in
                      (tuple(map(int, r.split(","))) for r in re.findall(r"\(([\d,]+)\)", body))}

    def test_maps(self):
        cs, h = nm.complexes(4), nm.Homology(4)
        self.assertEqual(sorted(self.table), sorted(cs))
        self.assertEqual({len(row) for row in self.table.values()}, {5})
        below = {(K, L) for K in cs for L in cs
                 if all(a <= b for a, b in zip(self.table[K], self.table[L]))}
        self.assertTrue(all((K, L) in below for K in cs for L in cs if nm.inside(K, L)))
        extra = [(K, L) for K, L in below if not nm.inside(K, L)]
        self.assertEqual(len(extra), 30)

        def matrix(K, L, d):
            """Degree zero by the labels of the points, zero above."""
            if nm.inside(K, L) or d == 0:
                return h.map(K, L, d)
            self.assertEqual(h.basis(K, d)[0], [])
            return []

        def compose(f, g):
            out = []
            for x in f:
                y = {}
                for c, a in x.items():
                    y = h.add(y, g[c], a)
                out.append(y)
            return out

        checked = 0
        for K, L in extra:
            triples = [(K, L, M) for M in cs if (L, M) in below] + [(J, K, L) for J in cs if (J, K) in below]
            for a, b, c in triples:
                self.assertIn((a, c), below)
                for d in range(3):
                    self.assertEqual(compose(matrix(a, b, d), matrix(b, c, d)), matrix(a, c, d))
                    checked += 1
        self.assertGreater(checked, 1000)


class GroupLemma(unittest.TestCase):
    def test_all_choices(self):
        """Every t of class (1,1,1) against the full subgroups of order 32."""
        slots = [(0, 1), (0, 2), (1, 2)]

        def mul(x, y):
            v = [(a + b) % 2 for a, b in zip(x[:3], y[:3])]
            s = [(x[3 + i] + y[3 + i] + x[i] * y[i]) % 2 for i in range(3)]
            w = [(x[6 + k] + y[6 + k] + x[i] * y[j]) % 2 for k, (i, j) in enumerate(slots)]
            return tuple(v + s + w)

        def generated(x, y):
            seen, stack = {(0,) * 9}, [(0,) * 9]
            while stack:
                z = stack.pop()
                for g in (x, y):
                    u = mul(z, g)
                    if u not in seen:
                        seen.add(u)
                        stack.append(u)
            return seen

        e = [tuple(int(i == j) for j in range(9)) for i in range(3)]
        patterns = {}
        for w in itertools.product((0, 1), repeat=6):
            t, hits = (1, 1, 1) + w, []
            for i, j, k in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                first, second = generated(e[i], e[j]), generated(e[k], t)
                self.assertEqual((len(first), len(second)), (32, 32))
                want = tuple((a + b) % 2 for a, b in zip(e[i][:3], e[j][:3]))
                hits.append(any(z[:3] == want for z in first & second))
            patterns[tuple(hits)] = patterns.get(tuple(hits), 0) + 1
        self.assertNotIn((True, True, True), patterns)
        self.assertEqual(sum(patterns.values()), 64)


PLANE = [(0, 1, 2), (0, 1, 5), (0, 2, 3), (0, 3, 4), (0, 4, 5),
         (1, 2, 4), (1, 3, 4), (1, 3, 5), (2, 3, 5), (2, 4, 5)]


def boundary(chain):
    out = {}
    for s, a in chain.items():
        for k in range(len(s)):
            f = s[:k] + s[k + 1:]
            out[f] = out.get(f, 0) + (-1) ** k * a
    return {f: a for f, a in out.items() if a}


class ProjectivePlane(unittest.TestCase):
    def test_suspensions(self):
        z = {s: 1 for s in PLANE}
        for q in range(2, 6):
            self.assertEqual(len({v for s in z for v in s}), 2 * q + 2)
            self.assertTrue(all(abs(a) == 1 for a in z.values()))
            rim = boundary(z)
            self.assertTrue(all(a % 2 == 0 for a in rim.values()))
            y = {f: a // 2 for f, a in rim.items()}
            self.assertEqual(boundary(y), {})
            # y modulo 2 is no sum of boundaries of the faces of z
            index = {f: i for i, f in enumerate({f for s in z for f in itertools.combinations(s, q)})}
            pivots = {}

            def reduce(v):
                while v and v.bit_length() in pivots:
                    v ^= pivots[v.bit_length()]
                return v
            for s in z:
                v = reduce(sum(1 << index[f] for f in itertools.combinations(s, q)))
                if v:
                    pivots[v.bit_length()] = v
            self.assertNotEqual(reduce(sum(1 << index[f] for f, a in y.items() if a % 2)), 0)
            # suspend with two more labels
            a, b = 2 * q + 2, 2 * q + 3
            z = {**{s + (a,): c for s, c in z.items()}, **{s + (b,): -c for s, c in z.items()}}


if __name__ == "__main__":
    unittest.main()
