"""Program a two-meter budget chain with one fixed four-opening gate.

python -B lab/test_growing_front.py --edges 2,1 1,2
python -B lab/test_growing_front.py
All edge parameters u,v are positive, denoting a change of (-u,+v).
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import groupby, pairwise, product
from math import gcd
import json
import sys
import unittest

if __package__:
    from .convex_words import Gate
    from .meter_probes import recover
else:
    from convex_words import Gate
    from meter_probes import recover


def slope(edge):
    u, v = edge
    return F(v, u+v)


def pulse_block(edge):
    """Walk from 0 to 3 by +p/q and -1, never leaving [0,3]."""
    u, v = edge
    if any(type(z) is not int or z < 1 for z in edge):
        raise ValueError('Use positive integer edge entries')
    p, q = u+2*v, u+v
    balance, minus = 0, p-3
    letters = []
    for _ in range(q+p-3):
        if minus and balance >= q:
            letters.append('P')
            balance -= q
            minus -= 1
        else:
            letters.append('Q')
            balance += p
        if not 0 <= balance <= 3*q:
            raise AssertionError('Unbalanced pulse list')
    if balance != 3*q or minus:
        raise AssertionError('Schedule missing a pulse')
    return 'F'.join(letters)


def program(edges):
    """Return the reduced word and its exposed (A,B) corners in dial order."""
    if not edges:
        raise ValueError('Supply at least one edge')
    word = 'F' + 'R'.join(map(pulse_block, edges)) + 'F'
    n, m = word.count('P'), word.count('Q')
    base = len(word)+2+3*(len(edges)+1)+n+int(n > 0)
    # All blocks start in low mode at the B-only price.
    a, b = base+4*m+4, base+2*m+2
    corners = [(a, b)]
    for _, group in groupby(sorted(edges, key=slope), key=slope):
        for u, v in group:
            a, b = a-u, b+v
        corners.append((a, b))
    return word, tuple(corners)


def inside(letter, s, x, y):
    if letter == 'R':
        return s <= 1 and x <= 1 and y >= 2
    if s < 2:
        return False
    if letter == 'F':
        return x <= 1 and y >= 2
    if letter == 'P':
        return x >= s and y >= 2
    if letter == 'Q':
        return x <= 1 and y <= s-2
    raise ValueError('Unknown letter')


ZERO = (0, 0, 0)
OPENINGS = {a: [p for p in product(range(4), repeat=3) if inside(a, *p)] for a in 'FPQR'}


def steps(x, y):
    """Twice each bill on one handle transition."""
    s, a, b = [abs(i-j) for i, j in zip(x, y)]
    return 3*s+a+2*b, 3*s+a+b


def lower(points):
    """Expose the lower convex chain in increasing B order."""
    stack = []
    for p in sorted(set(points), key=lambda z: (z[1], z[0])):
        a, b = p
        if stack and stack[-1][0] <= a:
            continue
        while len(stack) >= 2:
            (x, y), (u, v) = stack[-2:]
            if (v-y)*(u-a) < (b-v)*(x-u):
                break
            stack.pop()
        stack.append(p)
    return stack


def direct(word):
    """All integer poses and transitions, with convex pruning at each pose."""
    base = 2*(len(word)+2)
    current = {ZERO: [(base, base)]}
    for letter in word+'!':
        nxt = {}
        for t in OPENINGS.get(letter, [ZERO]):
            costs = []
            for z, group in current.items():
                du, dv = steps(z, t)
                costs.extend((u+du, v+dv) for u, v in group)
            nxt[t] = lower(costs)
        current = nxt
    return tuple((F(a, 2), F(b, 2)) for a, b in current[ZERO])


def reading(front, t):
    return min(t*a+(1-t)*b for a, b in front)


def learn(read, limit):
    """Value-only line intersection search, with integer bills in [0,limit]."""
    eps = F(1, (2*limit+1)**2)

    def affine(t, val):
        step = eps if t < 1 else -eps
        m = (read(t+step)-val)/step
        return val+(1-t)*m, val-t*m

    left = affine(F(0), read(F(0)))
    right = affine(F(1), read(F(1)))
    found = {left, right}
    pending = [(left, right)] if left != right else []
    while pending:
        first, last = pending.pop()
        a, b = first
        u, v = last
        t = F(v-b, a-b-u+v)
        val = read(t)
        if val < t*a+(1-t)*b:
            middle = affine(t, val)
            if middle in found:
                raise AssertionError('No progress')
            found.add(middle)
            pending += [(first, middle), (middle, last)]
    return tuple(sorted(found, reverse=True))


def directions(n):
    return sorted(((u, v) for u in range(1, n+1) for v in range(1, n+1)
                   if gcd(u, v) == 1), key=slope)


class GrowingFront(unittest.TestCase):
    def test_short_schedules(self):
        edges = list(product(range(1, 6), repeat=2))
        for sequence in [[d] for d in edges] + [[x, y] for x, y in pairwise(edges)]:
            word, expected = program(sequence)
            self.assertTrue(len(word) % 2 and all(a != b for a, b in pairwise(word)))
            self.assertEqual(direct(word), expected)
        self.assertEqual(program([(2, 1), (1, 2)]),
                         ('FQFPFQFQRQFPFQFPFQF', ((62, 48), (60, 49), (59, 51))))

    def test_fractional_visits(self):
        gate = Gate([OPENINGS[c] for c in 'FQ'],
                    [(F(3, 2), F(1, 2), 1), (F(3, 2), F(1, 2), F(1, 2))], [1, 1])
        for d in (3, 11, 127):
            caps = (25-F(1, d), 19+F(1, d))
            result = gate.solve([1, 2, 1, 2, 1], caps)
            self.assertEqual(result['costs'], caps)
            self.assertTrue(any(x.denominator > 2 for pose in result['poses'] for x in pose))

    def test_growing_chain(self):
        for n in (1, 2, 3, 4, 5):
            edges = directions(n)
            word, expected = program(edges)
            self.assertEqual(len(expected), len(edges)+1)
            self.assertEqual(direct(word), expected)
            self.assertEqual(recover(lambda t: reading(expected, t)), expected)
        for n in (1, 2, 4, 8, 16):
            word, expected = program(directions(n))
            calls = []

            def probe(t):
                calls.append(t)
                return reading(expected, t)

            self.assertEqual(learn(probe, 10*(len(word)+2)), expected)
            self.assertLessEqual(len(calls), 3*len(expected))

    def test_indistinguishable_intervals(self):
        edges = directions(4)
        base = []
        for (u, v), (w, z) in pairwise(edges):
            base.extend([(u+w, v+z)]*2)
        word, original = program(base)
        for i, ((u, v), (w, z)) in enumerate(pairwise(edges)):
            other = base.copy()
            other[2*i:2*i+2] = [(2*u, 2*v), (2*w, 2*z)]
            altered, new = program(other)
            self.assertEqual(len(altered), len(word))
            lo, hi = slope(edges[i]), slope(edges[i+1])
            knots = sorted({F(0), F(1), lo, hi} | {slope(d) for d in base+other})
            for t in knots + [(a+b)/2 for a, b in pairwise(knots)]:
                self.assertEqual(reading(new, t) != reading(original, t), lo < t < hi)


if __name__ == '__main__':
    if '--edges' in sys.argv:
        cli = ArgumentParser(description=__doc__)
        cli.add_argument('--edges', nargs='+', required=True,
                         type=lambda s: tuple(map(int, s.split(','))))
        word, corners = program(cli.parse_args().edges)
        print(json.dumps({'word': word, 'crossings': len(word), 'bills': corners}))
    else:
        unittest.main()
