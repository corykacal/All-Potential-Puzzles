"""Exact rational pricing for gates with disjoint convex hull windows."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
import json


def simplex(rows, objective):
    """Maximize c.x for A.x <= b, x >= 0, using Bland's index rule.

    Dictionary rows list the constant followed by nonbasic coefficients.
    In phase one a single artificial variable raises all bounds equally.
    """
    n = len(objective)
    free = list(range(n+1))
    basic = list(range(n+1, n+1+len(rows)))
    table = [[F(b)] + [-F(t) for t in a] + [F(1)] for a, b in rows]
    table += [[F(0)] + list(map(F, objective)) + [F(0)], [F(0)]*(n+1) + [F(-1)]]

    def pivot(r, k):
        line = table[r]
        coeff = line[k+1]
        line[k+1] = F(-1)
        line = [-v/coeff for v in line]
        for j, row in enumerate(table):
            factor = row[k+1]
            if j != r and factor:
                row[k+1] = 0
                table[j] = [a+factor*b for a, b in zip(row, line)]
        table[r] = line
        basic[r], free[k] = free[k], basic[r]

    def optimize(target):
        while True:
            choices = [(v, k) for k, v in enumerate(free)
                       if table[target][k+1] > 0 and (target == -1 or v != n)]
            if not choices:
                return
            _, k = min(choices)
            limits = [(-table[i][k+1], v, i) for i, v in enumerate(basic)
                      if table[i][k+1] < 0]
            if not limits:
                raise ValueError('Unbounded objective')
            pivot(min((table[i][0]/a, v, i) for a, v, i in limits)[2], k)

    if basic:
        r = min(range(len(basic)), key=lambda i: table[i][0])
        if table[r][0] < 0:
            pivot(r, n)
            optimize(-1)
            if table[-1][0] != 0:
                return None
            if n in basic:
                r = basic.index(n)
                choices = [k for k in range(len(free)) if table[r][k+1]]
                if choices:
                    pivot(r, choices[0])
                # Otherwise the artificial variable stays identically zero.
    optimize(-2)
    result = [F(0)] * n
    for i, v in enumerate(basic):
        if v < n:
            result[v] = table[i][0]
    return tuple(result)


def mixture(windows, count):
    """Barycentric constraints and sparse coordinate expressions."""
    start = 0
    poses, rows = [], []
    for window in windows:
        span = range(start, start+len(window))
        row = [0]*count
        for i in span:
            row[i] = 1
        rows += [(row, 1), ([-v for v in row], -1)]
        poses.append([dict(zip(span, column)) for column in zip(*window)])
        start += len(window)
    return poses, rows


def meet(a, b):
    """Two convex hulls intersect iff their mixture poses can agree."""
    n = len(a)+len(b)
    (u, v), rows = mixture((a, b), n)
    for left, right in zip(u, v):
        row = [left.get(i, 0)-right.get(i, 0) for i in range(n)]
        rows += [(row, 0), ([-v for v in row], 0)]
    return simplex(rows, [0]*n) is not None


class Gate:
    def __init__(self, windows, prices, rail):
        self.windows = [tuple(tuple(map(F, pt)) for pt in w) for w in windows]
        self.prices = [tuple(map(F, row)) for row in prices]
        self.rail = tuple(map(F, rail))
        if not self.rail or min(self.rail) <= 0 or len(self.prices) != len(self.rail):
            raise ValueError('Specify a positive rail price per meter')
        self.d = len(self.prices[0])
        if not self.d or any(len(row) != self.d or min(row) <= 0 for row in self.prices):
            raise ValueError('Use positive prices on all coordinates')
        if not self.windows or any(not w or any(len(pt) != self.d or min(pt) < 0 for pt in w)
                                   for w in self.windows):
            raise ValueError('Use nonempty hulls of nonnegative poses')
        if any(meet(a, b) for a, b in combinations(self.windows, 2)):
            raise ValueError('Windows must be disjoint, including boundaries')

    def solve(self, word, caps=None):
        """Minimize the maximum meter or the largest nonnegative cap excess.

        One-based labels. Even prefixes use the same endpoint charges for
        pruning. Only odd reduced words label complete solutions.
        """
        if not word or any(type(i) is not int or not 1 <= i <= len(self.windows) for i in word):
            raise ValueError('Invalid crossing word')
        caps = (F(0),)*len(self.rail) if caps is None else tuple(map(F, caps))
        if len(caps) != len(self.rail):
            raise ValueError('Use one cap per meter')
        windows = [self.windows[i-1] for i in word]
        start = sum(map(len, windows))
        n = start + self.d*(len(word)-1) + 1
        poses, rows = mixture(windows, n)
        for k, (a, b) in enumerate(zip(poses, poses[1:])):
            for j in range(self.d):
                for sign in (1, -1):
                    row = [0]*n
                    for i, c in a[j].items():
                        row[i] = sign*c
                    for i, c in b[j].items():
                        row[i] = -sign*c
                    row[start+k*self.d+j] = -1
                    rows.append((row, 0))
        for rates, p, cap in zip(self.prices, self.rail, caps):
            row = [0]*n
            for pose in (poses[0], poses[-1]):
                for rate, coord in zip(rates, pose):
                    for i, c in coord.items():
                        row[i] += rate*c
            row[start:-1] = rates*(len(word)-1)
            row[-1] = -1
            rows.append((row, cap-(len(word)+2)*p))
        result = simplex(rows, [0]*(n-1)+[-1])
        route = tuple(tuple(sum(result[i]*v for i, v in coord.items()) for coord in pose)
                      for pose in poses)
        path = ((0,)*self.d, *route, (0,)*self.d)
        travel = [sum(abs(a-b) for a, b in zip(col, col[1:])) for col in zip(*path)]
        costs = tuple((len(word)+2)*p + sum(x*c for x, c in zip(travel, rates))
                      for p, rates in zip(self.rail, self.prices))
        # Individual absolute bounds may be loose. Read costs from the actual route.
        excess = max([0] + [cost-cap for cost, cap in zip(costs, caps)])
        if excess != result[-1]:
            raise ArithmeticError('LP and direct travel disagree')
        return {'costs': costs, 'poses': route, 'excess': excess}

    def components(self, caps):
        prefix = [()]
        while prefix:
            w = prefix.pop()
            for i in range(1, len(self.windows)+1):
                if w and i == w[-1]:
                    continue
                child = w+(i,)
                if not self.solve(child, caps)['excess']:
                    if len(child) % 2:
                        yield child
                    prefix.append(child)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--word', nargs='+', type=int, default=[1, 2, 3])
    parser.add_argument('--caps', nargs='+', type=F)
    args = parser.parse_args()
    gate = Gate([[(1, 0)], [(2, 0), (0, 2)], [(0, 1)]], [(1, 2), (2, 1)], [1, 1])
    print(json.dumps(gate.solve(args.word, args.caps), default=str))
