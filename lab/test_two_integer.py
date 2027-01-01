"""Direct rational travel programs for the integer threshold gate.

The one-dimensional guard maps y to y/2 for 1/4 <= y <= 1.
An added constraint limits the slack at each visit. No orbit or
palindrome condition is imposed in the full linear programs.
"""
from fractions import Fraction as F
from itertools import pairwise, product
from math import ceil
import sys
import unittest

if __package__:
    from .convex_words import simplex
else:
    from convex_words import simplex

DECAY, DELTA, SCALE = F(1, 8), F(1, 32), 112
M, DIM = 4, 3
FULL = '--full' in sys.argv
if FULL:
    sys.argv.remove('--full')


def cone():
    # x = t*(1+y,2-y,1), p = (t/8)*(1+y/2,2-y/2,1)
    # Equalities are encoded by both signs. Box constraints are separate.
    equations = [(1, 1, -3, 0, 0, 0),
                 (0, 0, 0, 1, 1, -3),
                 (0, 0, -DECAY, 0, 0, 1),
                 (-DECAY/2, 0, DECAY/2, 1, 0, -1)]
    return (equations+[tuple(-v for v in a) for a in equations] +
            [(-1, 0, F(5, 4), 0, 0, 0), (1, 0, -2, 0, 0, 0)])


def inequalities(clipped):
    h = cone()
    c = 8*(max(abs(x) for row in h for x in row)+1)/DECAY
    # p <= 2 follows from p >= 0 and |p| <= lambda*|x| <= 1/2.
    loss = (DECAY,)*3+(-1,)*3
    slack = (0, 0, 0, -1, -1, M-1)
    neg = [tuple(-u for u in loss), tuple(-v for v in slack)]
    if clipped:
        neg.append(tuple(v-u for u, v in zip(loss, slack)))
    return neg+[tuple(k-c*(u+v) for k, u, v in zip(row, loss, slack)) for row in h]


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def optimum(rows, weights):
    values = simplex(rows, weights)
    if min(values) < 0 or any(dot(a, values) > b for a, b in rows):
        raise ArithmeticError('Infeasible solution')
    return values


def solve(r, first, clipped, initial=F(1)):
    """Maximize savings over physical slider readings and exact rise costs."""
    upper = (1+initial, 2-initial, 1)
    word = [first if i % 2 == 0 else ('B' if first == 'A' else 'A') for i in range(2*r+1)]
    n = len(word)
    # Seven variables at each visit, six positive rises between consecutive visits.
    size = n*7+(n-1)*6
    score = [0]*size
    rows = []

    def add(pairs, limit=0):
        row = [0]*size
        for j, v in pairs:
            row[j] += v
        rows.append((row, limit))

    def block(i, j):
        return i*7+(j if word[i] == 'A' else (j+3) % 6)

    for j in range(6):
        score[block(0, j)] = 1
    # The last slider is 1+w at A and 3-w at B. It rises on A-to-B.
    baseline = 6*DIM+(1 if first == 'A' else 3)
    score[6] = -1 if first == 'A' else 1
    local = inequalities(clipped)
    for i, letter in enumerate(word):
        start = 7*i
        for j, cap in enumerate(upper):
            add([(start+j, 1)], cap)
        for row in local:
            add(enumerate(row, start))
        add([(start+6, 1)]+[(start+j, -DELTA) for j in range(6)])
        if i:
            for j in range(6):
                extra = n*7+6*(i-1)+j
                add([(block(i-1, j), 1), (block(i, j), -1), (extra, -1)])
                score[extra] = -1
            if letter == 'B':
                baseline += 2
                score[start-1] += 1
                score[start+6] += 1
    result = optimum(rows, score)
    cost = n+2+2*SCALE*(baseline-sum(a*b for a, b in zip(score, result)))
    poses = []
    for i, letter in enumerate(word):
        w = result[i*7+6]
        last = 1+w if letter == 'A' else 3-w
        poses.append(tuple(3-result[block(i, j)] for j in range(6))+(last,))
    path = [(0,)*7, *poses, (0,)*7]
    total = sum(abs(a-b) for left, right in pairwise(path) for a, b in zip(left, right))
    if n+2+SCALE*total != cost:
        raise ArithmeticError('Linear program and meter disagree')
    return cost, poses


def plain(r, first):
    # A singleton A visit uses the bottom of the band, a B visit uses the top discount.
    h = M*(1+DECAY)
    if not r:
        tag = 1 if first == 'A' else 3-DELTA*h
        return 3+2*SCALE*(6*DIM+tag-h)
    z, k = (1, 9) if first == 'A' else (3, 72)
    tail = 2*SCALE*h*(1+DELTA-2*DELTA/(1-DECAY))*DECAY**r
    return 2*r+3+2*SCALE*(6*DIM+z+2*r)-k-tail


def prefix():
    """A single four-visit LP proves the lower bound at all later lengths."""
    # K_0 >= lambda*c; K_j,2-K_j >= c for j>0, with c=2*delta*(1+lambda).
    c = 2*DELTA*(1+DECAY)
    size = 4*6+3*3
    rows = []
    objective = [0]*size

    def add(terms, bound=0):
        row = [0]*size
        for k, val in terms:
            row[k] += val
        rows.append((row, bound))

    for j in range(3):
        objective[j] += DECAY*c
    for i in range(4):
        start = 6*i
        for j, cap in enumerate((2, 1, 1)):
            add([(start+j, 1)], cap)
        for row in inequalities(True):
            add(enumerate(row, start))
        weight = c+(2*DELTA if i else 0)
        for j in range(3):
            objective[start+j] -= weight*DECAY
            objective[start+3+j] += weight
            if i:
                idx = 24+3*(i-1)+j
                objective[idx] -= c
                for sign in (-1, 1):
                    add([(start+j, sign), (start-3+j, -sign), (idx, -1)])
    result = optimum(rows, objective)
    dual = [([-row[j] for row, _ in rows], -v) for j, v in enumerate(objective)]
    bounds = [cap for _, cap in rows]
    multipliers = optimum(dual, [-cap for cap in bounds])
    if dot(bounds, multipliers) != dot(objective, result):
        raise ArithmeticError('Primal and dual values differ')
    return 2*SCALE*(M*DECAY*c-dot(objective, result))


def record(r, first):
    """Build a legal restricted route by reducing scale when the guard fails."""
    poses = []
    scale, y = F(1), F(1)
    for i in range(r+1):
        x = tuple(scale*u for u in (1+y, 2-y, 1))
        scale *= DECAY*(1-max(F(0), F(1, 4)-y)/128)
        y /= 2
        p = tuple(scale*u for u in (1+y, 2-y, 1))
        if (min(x+p) < 0 or any(z > hi for z, hi in zip(x, (2, 1, 1)))
                or any(dot(row, x+p) > 0 for row in inequalities(True))):
            raise ArithmeticError('Outside the restricted opening')
        width = DELTA*sum(x+p)
        if (first == 'A') == (i % 2 == 0):
            poses.append(tuple(3-a for a in x+p)+(1+width if r else 1,))
        else:
            poses.append(tuple(3-a for a in p+x)+(3-width,))
    path = [(0,)*7]+poses
    return 2*r+3+2*SCALE*sum(abs(a-b) for u, v in pairwise(path) for a, b in zip(u, v))


class IntegerGate(unittest.TestCase):
    def test_full_lists(self):
        for r, first, clipped in product(range(4 if FULL else 2), 'AB', (False, True)):
            actual, _ = solve(r, first, clipped)
            expected = plain(r, first)
            if clipped and r == 3:
                expected += F(231, 2097152)
            self.assertEqual(actual, expected)

    def test_guard(self):
        # Failure of the very first transition can already change rounding.
        for start, excess in zip('AB', [F(7, 64), F(231, 2048)]):
            self.assertEqual(solve(0, start, True, F(0))[0], plain(0, start)+excess)
            self.assertEqual(solve(1, start, True, F(1, 4))[0], plain(1, start)+F(231, 32768))

    def test_first_whole_unit_gap(self):
        # Prefix penalty applies for every r>=4, both starts. At r=9 it
        # overtakes the remaining fractional discount, which then decreases.
        penalty = prefix()
        self.assertEqual(penalty, F(119, 8388608))
        for first in 'AB':
            for r in range(13):
                target = plain(r, first)
                witness = record(r, first)
                self.assertLessEqual(target, witness)
                if r >= 4:
                    self.assertLessEqual(target+penalty, witness)
                self.assertEqual(ceil(witness)-ceil(target), int(r >= 9))
            whole = 8300 if first == 'A' else 8685
            self.assertEqual(whole-plain(9, first), F(1935, 268435456))
            self.assertGreater(plain(9, first)+penalty, whole)
            self.assertLess(record(9, first), whole+1)


if __name__ == '__main__':
    unittest.main()
