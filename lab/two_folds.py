"""Two full-dimensional convex gates driven by a monotone piecewise-linear map.

python -B lab/two_folds.py --delay 3 --first B --lp
python -B lab/two_folds.py --counter 12
The LP prices the complete word without a symmetry or orbit assumption.
"""
import argparse
from fractions import Fraction as Q
from itertools import pairwise
import json

if __package__:
    from .convex_words import simplex
else:
    from convex_words import simplex


def exact(x):
    if type(x) not in (Q, int, str):
        raise ValueError('Use integers or exact fractions.')
    return Q(x)


def travel(poses):
    home = (0,)*len(poses[0])
    return len(poses)+2+sum(abs(x-y) for a, b in pairwise((home, *poses, home))
                            for x, y in zip(a, b, strict=True))


def visits(r, first, even=False):
    if type(r) is not int or r < 0 or first not in ('A', 'B'):
        raise ValueError('Use r >= 0 and start A or B.')
    return [('A', 'B')[(i+(first == 'B')) % 2] for i in range(2*r+1+int(even))]


class Folds:
    def __init__(self, initial, rows):
        self.u = tuple(map(exact, initial))
        self.rows = tuple(tuple(tuple(map(exact, a)) for a in row) for row in rows)
        self.m = len(self.u)
        if not self.m or min(self.u) < 1 or max(self.u) > 2:
            raise ValueError('Initial coordinates must be in [1,2].')
        if len(self.rows) != self.m or not all(self.rows):
            raise ValueError('Specify a nonempty list of linear forms per output.')
        if any(len(a) != self.m or min(a) < 0 or not any(a) for row in self.rows for a in row):
            raise ValueError('Use nonnegative nonzero coefficient rows of the correct length.')
        if any(b > a for a, b in zip(self.u, self.step(self.u))):
            raise ValueError('Initial box is not invariant.')
        self.bound = max(sum(max(a[j] for a in row) for row in self.rows)
                         for j in range(self.m))

    def step(self, x):
        return tuple(min(sum(t*v for t, v in zip(a, x, strict=True)) for a in row)
                     for row in self.rows)

    def orbit(self, n):
        points = [self.u]
        for _ in range(n):
            points.append(self.step(points[-1]))
        return points

    def price(self, r, first='A', even=False):
        """Even blocks count slider travel alone. Odd words include the rail."""
        if self.bound > 1:
            raise ValueError('The column bound exceeds one. Use solve_full instead.')
        visits(r, first, even)
        x, p = self.orbit(r+1)[-2:]
        if even:
            return 2*(6*self.m-2*sum(p))+2*r+6
        tag = (1 if r == 0 else r+2) if first == 'A' else r+3
        return 2*r+3+2*(6*self.m-sum(x)-sum(p)+tag)

    def pose(self, letter, x, p, tag):
        if letter == 'B':
            x, p = p, x
        return tuple(3-t for t in (*x, *p))+(tag,)

    def witness(self, r, first='A', even=False):
        """Produce one actual crossing table for the orbit strategy."""
        word = visits(r, first, even)
        sequence = self.orbit(r+1)
        poses = []
        for i, letter in enumerate(word):
            j = min(i, len(word)-1-i)
            tag = 3 if letter == 'B' else (1 if not r else 2)
            poses.append(self.pose(letter, sequence[j], sequence[j+1], tag))
        return poses

    def check(self, poses, first='A', even=False):
        """Test directly against the local inequalities and sum total variation."""
        m = self.m
        word = visits(len(poses)//2-int(even), first, even)
        for letter, z in zip(word, poses, strict=True):
            if len(z) != 2*m+1 or not (1 if letter == 'A' else 3) <= z[-1] <= (
                    2 if letter == 'A' else 4):
                raise ValueError('Wrong slot or dimension.')
            x, p = tuple(3-v for v in z[:m]), tuple(3-v for v in z[m:-1])
            if letter == 'B':
                x, p = p, x
            if not all(0 <= v <= cap for v, cap in zip(x+p, self.u+self.step(x))):
                raise ValueError('Reading outside slot.')
        return travel(poses)-(len(poses)+2 if even else 0)

    def solve_full(self, r, first='A', even=False):
        """One variable per local coordinate on every visit. No folding.

        With resets at zero, variation is twice total positive rise. Only
        actual rises between successive crossings need auxiliary variables.
        """
        word = visits(r, first, even)
        m, d = self.m, 2*self.m+1
        n = len(word)
        size = (2*n-1)*d
        objective = [0]*(n*d)+[-1]*((n-1)*d)
        rows = []

        def add(terms, cap):
            row = [0]*size
            for j, v in terms:
                row[j] += v
            rows.append((row, cap))

        def world(i, k):
            # Write the physical coordinate as offset + sign * variable.
            if k == 2*m:
                return (1 if word[i] == 'A' else 3), 1, i*d+k
            local = k if word[i] == 'A' else (k+m) % (2*m)
            return 3, -1, i*d+local

        initial = 0
        for k in range(d):
            base, sign, j = world(0, k)
            initial += base
            objective[j] -= sign
        for i in range(n):
            start = i*d
            add([(start+2*m, 1)], 1)
            for j in range(m):
                add([(start+j, 1)], self.u[j])
                for a in self.rows[j]:
                    add([(start+m+j, 1)] + [(start+h, -v) for h, v in enumerate(a) if v], 0)
            if i:
                for k in range(d):
                    old, sign0, j = world(i-1, k)
                    new, sign1, h = world(i, k)
                    add([(h, sign1), (j, -sign0), ((n+i-1)*d+k, -1)], old-new)
        values = simplex(rows, objective)
        if values is None:
            raise ArithmeticError('Gate LP unexpectedly infeasible.')
        poses = []
        for i in range(n):
            coords = [world(i, k) for k in range(d)]
            poses.append(tuple(b+s*values[j] for b, s, j in coords))
        price = (0 if even else n+2)+2*(initial-sum(a*v for a, v in zip(objective, values)))
        if self.check(poses, first, even) != price:
            raise ArithmeticError('LP and direct trajectory disagree.')
        return price, poses

def delayed(n, clipped=True):
    """The only optional constraint is p1 <= x2/(2+2^(2-n))."""
    if type(n) is not int or n < 1:
        raise ValueError('Delay must be a positive integer.')
    row = [(Q(1, 2), 0)]
    if clipped:
        row.append((0, 1/(2+Q(4, 2**n))))
    return Folds((1, 2), [row, [(Q(1, 4), Q(1, 4))]])


def counter(a, clipped=True, b=0):
    """One instruction on signed pairs. The last coordinate observes halt."""
    if any(type(v) is not int or v < 0 for v in (a, b)):
        raise ValueError('Start with nonnegative integer counters.')
    m = 9
    scale = max(1, a, b)
    initial = [1+Q(v, scale) for v in (a, 0, b, 0, 1, 0, 0, 0, 0)]
    # Coordinates are a+, a-, b+, b-, i+, i-, h+, h-, observer.
    # A tuple of indices denotes their sum, including multiplicities.
    summands = [
        [(0, 5, 1)], [(1, 4, 1), (1, 0, 5)],
        [(2,)], [(3,)], [(4, 1), (0, 5)], [(5, 1)],
        [(6, 4, 5, 1)], [(7, 5, 4, 1), (7, 5, 0, 5)],
        [(6,), (7,)] if clipped else [(6,)]]
    coeffs = [[[1+indices.count(j) for j in range(m)] for indices in row]
              for row in summands]
    divisor = 8*m*max(max(form) for row in coeffs for form in row)
    return Folds(initial, [[[Q(x, divisor) for x in v] for v in row] for row in coeffs])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--counter', type=int)
    group.add_argument('--delay', type=int, default=3)
    parser.add_argument('--r', type=int, help='Use 2r+1 traversals')
    parser.add_argument('--first', choices=['A', 'B'], default='A')
    parser.add_argument('--lp', action='store_true', help='Also solve full LP for small cases')
    parser.add_argument('--show', choices=['summary', 'poses', 'model'], default='summary')
    args = parser.parse_args()
    reports = []
    for clipped in (False, True):
        if args.counter is None:
            model = delayed(args.delay, clipped)
            first_split = args.delay
        else:
            model = counter(args.counter, clipped)
            first_split = args.counter+1
        r = first_split if args.r is None else args.r
        price = model.price(r, args.first)
        item = {'extra_facet': clipped, 'first': args.first, 'length': 2*r+1,
                'column_bound': model.bound, 'price': price}
        if args.show == 'poses':
            item['poses'] = model.witness(r, args.first)
        if args.show == 'model':
            item.update(initial=model.u, rows=model.rows)
        if args.lp:
            item['lp_price'], _ = model.solve_full(r, args.first)
            if item['lp_price'] != price:
                raise ArithmeticError('LP and orbit disagree.')
        reports.append(item)
    print(json.dumps({'designs': reports, 'difference': reports[1]['price']-reports[0]['price']},
                     default=str, indent=2))
