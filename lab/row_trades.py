"""Exact weighted rows on fixed labels, shared across any number of settings."""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import combinations
from math import gcd


def bits(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length()-1
        mask -= x


def indices(mask):
    return tuple(bits(mask))


def dot(w, mask):
    return sum(w[i] for i in bits(mask))


def mask_of(n, face):
    result = 0
    for i in face:
        if type(i) is not int or not 0 <= i < n:
            raise ValueError('Use labels from 0 through n-1')
        result |= 1 << i
    return result


@dataclass(frozen=True)
class Result:
    rows: tuple       # (integer weights, one cap per setting)
    cuts: tuple       # each cut is a tuple of (demand id, legal mask, multiplicity)


class Model:
    """Supply each setting by facets or any generating list of faces."""
    def __init__(self, n, settings):
        if type(n) is not int or n < 1:
            raise ValueError('Use a positive stage count')
        self.n = n
        self.legal, self.facets, self.demands = [], [], []
        for t, faces in enumerate(settings):
            legal = {0}
            for face in faces:
                legal.add(mask_of(n, face))
            for x in sorted(legal, reverse=True):
                y = x
                while y:
                    legal.add(y)
                    y = (y-1) & x
            self.legal.append(legal)
            self.facets.append([x for x in sorted(legal)
                                if all(x | 1 << j not in legal for j in range(n) if not x >> j & 1)])
            self.demands.extend((t, x) for x in range(1, 1 << n)
                                if x not in legal and all(x ^ 1 << j in legal for j in bits(x)))
        if not self.legal:
            raise ValueError('Supply at least one setting')
        self.columns = {}
        for j, (t, x) in enumerate(self.demands):
            for f in self.facets[t]:
                self.columns[j, f] = tuple(1+((x >> i) & 1)-((f >> i) & 1) for i in range(n))

    def pairs(self):
        """All unit pair conflicts, including trades between two settings."""
        for a, b in combinations(range(len(self.demands)), 2):
            s, x = self.demands[a]
            t, y = self.demands[b]
            for f in self.facets[s]:
                if (x & y) & ~f:
                    continue
                g = (x & y) | ((x | y) & ~f)
                if g in self.legal[t]:
                    yield ((a, f, 1), (b, g, 1))
                    break

    def row(self, w):
        return tuple(w), tuple(max(dot(w, f) for f in F) for F in self.facets)

    def separate(self, ids):
        """Return (row, None) or (None, trade) by fraction-free simplex."""
        keys = []
        seen = set()
        for j in ids:
            for f in self.facets[self.demands[j][0]]:
                k = j, f
                if self.columns[k] not in seen:
                    seen.add(self.columns[k])
                    keys.append(k)
        n, m = self.n, len(keys)
        rows = [[self.columns[k][i] for k in keys]+[int(i == j) for j in range(n)]+[1]
                for i in range(n)]
        rows.append([-1]*m+[0]*(n+1))
        basic = list(range(m, m+n))
        den = 1
        while rows[-1][-1] < den:
            enter = next((j for j in range(n+m) if rows[-1][j] < 0), None)
            if enter is None:
                w = rows[-1][m:m+n]
                g = gcd(*w) or 1
                return self.row(tuple(a//g for a in w)), None
            pivot = None
            for i in range(n):
                if rows[i][enter] <= 0:
                    continue
                if pivot is None:
                    pivot = i
                    continue
                diff = rows[i][-1]*rows[pivot][enter]-rows[pivot][-1]*rows[i][enter]
                if diff < 0 or (not diff and basic[i] < basic[pivot]):
                    pivot = i
            if pivot is None:
                raise AssertionError('Unexpected unbounded trade program')
            p = rows[pivot]
            factor = p[enter]
            for i, row in enumerate(rows):
                if i != pivot:
                    c = row[enter]
                    rows[i] = [(factor*x-c*y)//den for x, y in zip(row, p)]
            basic[pivot] = enter
            den = factor
        terms = [(keys[j], rows[i][-1]) for i, j in enumerate(basic)
                 if j < m and rows[i][-1] > 0]
        g = gcd(*(v for _, v in terms))
        return None, tuple((j, f, v//g) for (j, f), v in terms)

    def verify(self, result):
        """Check exact supports and impossibility of saving a row without invoking the LP."""
        for w, caps in result.rows:
            if len(w) != self.n or len(caps) != len(self.legal):
                return False
            if any(type(x) is not int or x < 0 for x in (*w, *caps)):
                return False
        for t, faces in enumerate(self.legal):
            actual = {x for x in range(1 << self.n)
                      if all(dot(w, x) <= b[t] for w, b in result.rows)}
            if actual != faces:
                return False
        for cut in result.cuts:
            if not cut:
                return False
            diff = [0]*self.n
            for j, f, v in cut:
                if type(j) is not int or not 0 <= j < len(self.demands) or type(v) is not int or v < 1:
                    return False
                t, x = self.demands[j]
                if f not in self.legal[t]:
                    return False
                for i in bits(x):
                    diff[i] += v
                for i in bits(f):
                    diff[i] -= v
            if max(diff) > 0:
                return False
        return not result.rows or coloring(len(self.demands), result.cuts, len(result.rows)-1) is None

    def solve(self):
        cuts = list(self.pairs())
        cached = {}
        k = 0
        while True:
            classes = coloring(len(self.demands), cuts, k)
            if classes is None:
                k += 1
                continue
            rows = []
            for group in classes:
                if group not in cached:
                    cached[group] = self.separate(bits(group))
                row, conflict = cached[group]
                if conflict:
                    cuts.append(conflict)
                else:
                    rows.append(row)
            if len(rows) == len(classes):
                return Result(tuple(rows), tuple(cuts))


def coloring(n, cuts, k):
    """Exact hypergraph coloring by saturation and first occurrence of each color."""
    adj = [0]*n
    higher = [[] for _ in adj]
    for cut in cuts:
        ids = {j for j, _, _ in cut}
        if len(ids) == 2:
            a, b = ids
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        else:
            mask = sum(1 << j for j in ids)
            for j in ids:
                higher[j].append(mask ^ 1 << j)
    degrees = [x.bit_count() for x in adj]
    groups, banned = [], []

    def search(left):
        if not left:
            return tuple(groups)
        best = None
        for i in bits(left):
            options = [j for j, mask in enumerate(banned)
                       if not mask >> i & 1 and not any(groups[j] & x == x for x in higher[i])]
            if not options and len(groups) == k:
                return None
            score = len(options), -degrees[i]
            if best is None or score < best:
                best, item, choices = score, i, options
        flag = 1 << item
        for j in choices:
            old = banned[j]
            banned[j] |= adj[item]
            groups[j] |= flag
            out = search(left ^ flag)
            if out is not None:
                return out
            groups[j] ^= flag
            banned[j] = old
        if len(groups) < k:
            groups.append(flag)
            banned.append(adj[item])
            out = search(left ^ flag)
            groups.pop()
            banned.pop()
            return out
        return None

    return search((1 << n)-1)


def example(name):
    """The two switches, or the nine-stage presentation of order five."""
    if __package__:
        from . import turn_orders, order_five
    else:
        import turn_orders, order_five
    if name == 'five':
        return Model(9, [[face for patch in order_five.triangles() for face in patch]])
    selected = {'middle': [(1, 0), (0, 1)], 'switch': [(1, 0), (0, 1), (1, 1)]}
    return Model(8, [turn_orders.supports(turn_orders.settings(*s)) for s in selected[name]])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=('five', 'middle', 'switch'), nargs='?', default='switch')
    model = example(parser.parse_args().case)
    result = model.solve()
    if not model.verify(result):
        raise AssertionError('Invalid certificate')
    print(len(model.demands), 'demands,', len(result.cuts), 'cuts,', len(result.rows), 'rows')
    for weights, limits in result.rows:
        print(*weights, ' / ', *limits)
