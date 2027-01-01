"""Compile a stochastic word calculation into two explicit simplex gates."""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json

S, A, D = 0, 1, 2
ALPHA = Q(1, 8)


def vector(row):
    if any(isinstance(t, float) for t in row):
        raise TypeError("Use exact rational coordinates")
    return tuple(map(Q, row))


def scaled(x):
    return tuple(ALPHA*t for t in x)


class Orbit:
    def __init__(self, matrices, start, accept, cut):
        self.pi, self.f = map(vector, (start, accept))
        self.cut = vector([cut])[0]
        self.matrices = [tuple(map(vector, m)) for m in matrices]
        self.n = len(self.pi)
        self.k = len(self.matrices)
        if (not self.n or not self.k or len(self.f) != self.n or min(self.f) < 0
                or max(self.f) > 1 or not 0 < self.cut < 1):
            raise ValueError("Invalid output vector, alphabet, or cutpoint")
        if any(len(m) != self.n for m in self.matrices):
            raise ValueError("Use one square matrix per symbol")
        for row in [self.pi]+[r for m in self.matrices for r in m]:
            if len(row) != self.n or min(row) < 0 or sum(row) != 1:
                raise ValueError("Use probability rows")
        self.zero = (Q(0),)*self.n
        self.letters = range(self.k+3)
        self.ports = [(S, A), (D, A)]
        for x in range(3, self.k+3):
            self.ports.extend([(A, x), (x, D)])
        self.dimension = len(self.ports)*self.n + 1 + len(self.letters)
        self.base = self.k+4

    def emit(self, label, x):
        if label < 3:
            return scaled(self.pi if label == S else x)
        m = self.matrices[label-3]
        return scaled(sum(v*a for v, a in zip(x, col)) for col in zip(*m))

    def excess(self, x):
        return sum(v*(f-self.cut) for v, f in zip(x, self.f))

    def pose(self, label, x, raised):
        if label not in self.letters or min(x) < 0 or sum(x) > 1 or len(x) != self.n:
            raise ValueError("Invalid pose")
        if label == S and any(x):
            raise ValueError("The source has no variable input")
        out = self.emit(label, x)
        row = []
        for i, j in self.ports:
            row.extend(out if label == i else x if label == j else self.zero)
        z = (1+ALPHA*raised if label == S else
             1+ALPHA*self.excess(x) if label == D else 0)
        row.append(z)
        slack = self.base+Q(sum(x), 2)-sum(row)
        assert slack > 1
        row.extend(slack if i == label else 0 for i in self.letters)
        return tuple(row)

    def vertices(self, label, raised=False, solid=True):
        anchor = self.pose(label, self.zero, raised)
        vertices = [anchor]
        pivot = set()
        if label != S:
            start = self.n*next(i for i, (_, dest) in enumerate(self.ports) if dest == label)
            pivot.update(range(start, start+self.n))
            for i in range(self.n):
                x = tuple(int(i == j) for j in range(self.n))
                vertices.append(self.pose(label, x, raised))
        if solid:
            private = self.dimension-len(self.letters)+label
            for j in range(self.dimension):
                if j not in pivot:
                    row = list(anchor)
                    row[private] += 1
                    row[j] += Q(1, 4)
                    vertices.append(tuple(row))
        return vertices

    def optimal(self, word):
        """Use the directed dependencies between occurrences, including collisions."""
        if (not word or any(i not in self.letters for i in word)
                or any(i == j for i, j in zip(word, word[1:]))):
            raise ValueError("Use a nonempty reduced word")
        edges = [[] for _ in word]
        waiting = [[] for _ in word]
        for i, (a, b) in enumerate(zip(word, word[1:])):
            if (a, b) in self.ports:
                edges[i].append(i+1)
            if (b, a) in self.ports:
                edges[i+1].append(i)
        count = [0]*len(word)
        for row in edges:
            for j in row:
                count[j] += 1
        stack = [i for i, c in enumerate(count) if c == 0]
        xs = [None]*len(word)
        while stack:
            i = stack.pop()
            xs[i] = tuple(map(max, zip(*waiting[i]))) if waiting[i] else self.zero
            for j in edges[i]:
                waiting[j].append(self.emit(word[i], xs[i]))
                if len(waiting[j]) == count[j]:
                    stack.append(j)
        return xs

    def price(self, word, raised=False):
        path = [self.pose(i, x, raised) for i, x in zip(word, self.optimal(word))]
        reset = (0,)*self.dimension
        return len(word)+2+sum(abs(a-b) for p, q in zip([reset]+path, path+[reset])
                               for a, b in zip(p, q))


def spell(bits, repeats=1):
    if not bits or repeats < 1 or set(bits)-set('01'):
        raise ValueError("Use nonempty binary input and a positive repetition count")
    chunk = [a for b in bits for a in (A, 3+int(b), D)] + [S]
    result = [S]+chunk*repeats
    if len(result) % 2 == 0:
        result.append(A)
    return tuple(result)


def example():
    # Symbol 0 preserves the state, symbol 1 exchanges the states.
    return Orbit([[[1, 0], [0, 1]], [[0, 1], [1, 0]]], [1, 0], [0, 1], Q(1, 2))


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('bits', nargs='?', default='1')
    cli.add_argument('--repeat', type=int, default=1)
    cli.add_argument('--show', choices=['prices', 'windows'], default='prices')
    args = cli.parse_args()
    gate = example()
    seq = spell(args.bits, args.repeat)
    left, right = (gate.price(seq, flag) for flag in [False, True])
    report = dict(handles=gate.dimension, length=len(seq), original=left, shifted=right,
                  saving=left-right)
    if args.show == 'windows':
        report.update(original_windows=[gate.vertices(i) for i in gate.letters],
                      shifted_source=gate.vertices(S, True))
    print(json.dumps(report, default=str))
