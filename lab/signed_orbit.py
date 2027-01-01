"""Five translations of one simplex for a five-symbol stochastic calculation.

Rows are exact probabilities. Geometric outputs use integer or Fraction entries.
This compiler builds a device, without attempting the undecidable comparison.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json

if __package__:
    from .orbit_gate import A, D, S, Orbit, spell
else:
    from orbit_gate import A, D, S, Orbit, spell

X, Y = 3, 4
CODES = ('0', '10', '110', '1110', '1111')
EPS = Q(1, 256)
BASE = 256
SHIFT = 48*EPS
# Tail and head. The X and Y openings read bits zero and one.
PORTS = ((S, A), (D, A), (A, X), (A, Y), (X, D), (Y, D))


def word(symbols, repeats=1):
    if any(i not in range(5) for i in symbols):
        raise ValueError('Symbols must be in 0..4')
    return spell(''.join(CODES[i] for i in symbols)[::-1], repeats)


def full_rank(square):
    """Exact elimination, stopping at the first missing pivot."""
    rows = [list(map(Q, row)) for row in square]
    for i in range(len(rows)):
        j = next((r for r in range(i, len(rows)) if rows[r][i]), None)
        if j is None:
            return False
        rows[i], rows[j] = rows[j], rows[i]
        for r in range(i+1, len(rows)):
            if rows[r][i]:
                t = rows[r][i]/rows[i][i]
                rows[r] = [a-t*b for a, b in zip(rows[r], rows[i])]
    return True


class Decoder:
    labels = range(5)

    def __init__(self, matrices, start, output, cut=Q(1, 6)):
        g = Orbit(matrices, start, output, cut)
        if g.k != 5 or g.n > 6:
            raise ValueError('Use five matrices, each with 1 to 6 states')
        self.pi, self.s = g.pi, tuple(f-g.cut for f in g.f)
        self.h, self.matrices = g.n, g.matrices
        self.sizes = (0, 4*g.n, 4*g.n, g.n, 4*g.n)
        self.widths = tuple(g.n*i for i in (1, 4, 1, 4, 4, 4))
        self.dim = sum(self.widths)+6

    def emission(self, src, dst, x):
        """Linear part of the affine signal, before scaling and adding one."""
        n = self.h

        def apply(i):
            return tuple(sum(a*b for a, b in zip(row, x[:n])) for row in self.matrices[i])

        if src == S:
            return self.s
        if src == X:
            return sum((apply(i) for i in range(4)), ())
        if src == Y:
            return x[n:]+apply(4)
        if dst == X:
            return x[:n]
        return x

    def pose(self, label, x, raised=False, prototype=False):
        """A point on the unlifted face. Omit the source input on the template."""
        d = self.sizes[label]
        if len(x) != d or any(u < -1 for u in x) or sum(x) > d:
            raise ValueError('Signed local state outside the simplex')
        row = []
        for (i, j), w in zip(PORTS, self.widths):
            if label == i:
                val = (0,)*w if prototype and i == S else self.emission(i, j, x)
                row.extend(1+EPS*u for u in val)
            elif label == j:
                row.extend(1+u for u in x[:w])
            else:
                row.extend((0,)*w)
        z = 0
        if label == S:
            z = 1+int(raised)*SHIFT
        if label == D:
            z = 1+EPS*sum(a*b for a, b in zip(self.pi, x))
        row.append(z)
        row.extend((0,)*5)
        row[-5+label] = BASE+Q(d+sum(x), 2)-sum(row)
        assert row[-5+label] > 1 and len(row) == self.dim and min(row) >= 0
        return tuple(row)

    def template(self):
        """Return (vertices of common simplex, L). Independent of the output column."""
        prototypes, anchors = [], []
        for i, d in enumerate(self.sizes):
            low = (-1,)*d
            anchor = self.pose(i, low, prototype=True)
            anchors.append(anchor)
            prototypes.append((i, anchor))
            for j in range(d):
                p = low[:j]+(2*d-1,)+low[j+1:]
                prototypes.append((i, self.pose(i, p, prototype=True)))
        pivots = list(range(self.h, 14*self.h))+list(range(self.dim-4, self.dim))
        assert len(pivots)+1 == len(prototypes)
        for L in range(1125, 1130):
            lifted = [tuple(v+L*int(j >= self.dim-5 and j != self.dim-5+i)
                            for j, v in enumerate(p)) for i, p in prototypes]
            if full_rank([[p[j] for j in pivots]+[1] for p in lifted]):
                break
        else:
            raise AssertionError('No pivot among five heights')
        q = [sum(col)*Q(1, 5)+4*L*Q(j >= self.dim-5, 5)
             for j, col in enumerate(zip(*anchors))]
        for j in range(self.dim):
            if j not in pivots:
                point = q.copy()
                point[j] += 1
                lifted.append(tuple(point))
        return lifted, L

    def translation(self, i, L, raised=False):
        anchor = (-1,)*self.sizes[i]
        old = self.pose(i, anchor, prototype=True)
        new = self.pose(i, anchor, raised)
        return tuple(2+int(j == self.dim-5+i)*2*L+b-a
                     for j, (a, b) in enumerate(zip(old, new)))

    def optimal(self, seq):
        """Determine signed inputs by following dependencies on the occurrence path."""
        if not seq or any(a not in self.labels for a in seq):
            raise ValueError('Empty or unknown record')
        out = [[] for _ in seq]
        need = [0]*len(seq)
        for i, (a, b) in enumerate(zip(seq, seq[1:])):
            if a == b:
                raise ValueError('Use a reduced word')
            if (a, b) in PORTS:
                out[i].append(i+1)
                need[i+1] += 1
            elif (b, a) in PORTS:
                out[i+1].append(i)
                need[i] += 1
        inputs = [[-1]*self.sizes[a] for a in seq]
        todo = [i for i, n in enumerate(need) if not n]
        while todo:
            i = todo.pop()
            for j in out[i]:
                val = self.emission(seq[i], seq[j], tuple(inputs[i]))
                for r, v in enumerate(val):
                    inputs[j][r] = max(inputs[j][r], EPS*v)
                need[j] -= 1
                if not need[j]:
                    todo.append(j)
        return list(map(tuple, inputs))

    def price(self, seq, L, raised=False):
        """Direct travel on the optimizing active faces of the translated openings."""
        prev, total = (0,)*self.dim, len(seq)+2
        for i, x in zip(seq, self.optimal(seq)):
            current = tuple(2+a+L*(int(j >= self.dim-5)+int(j == self.dim-5+i))
                            for j, a in enumerate(self.pose(i, x, raised)))
            total += sum(abs(a-b) for a, b in zip(prev, current))
            prev = current
        return total+sum(prev)


def demo(n=6):
    """A rational test fixture. The source theorem uses different fixed matrices."""
    matrices = [[[Q(int(j == (i+b+1) % n), 2)+Q(1, 2*n) for j in range(n)]
                 for i in range(n)] for b in range(5)]
    return Decoder(matrices, [1]+[0]*(n-1), [0, 1]+[0]*(n-2))


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('symbols', nargs='*', type=int)
    cli.add_argument('--geometry', action='store_true')
    args = cli.parse_args()
    gate = demo()
    shape, L = gate.template()
    seq = word(args.symbols or [0])
    costs = [gate.price(seq, L, flag) for flag in (False, True)]
    data = dict(dimension=gate.dim, crossings=len(seq), vertices=len(shape),
                prices=costs, saving=costs[0]-costs[1])
    if args.geometry:
        data.update(simplex=shape, translations=[gate.translation(i, L) for i in gate.labels],
                    shifted_source=gate.translation(S, L, True))
    print(json.dumps(data, default=str))
