"""Compile finite permutation tables onto a cyclic line. See research/words/power_line.md."""
from dataclasses import dataclass
from math import isqrt

if __package__:
    from .power_tape import _reflections
else:
    from power_tape import _reflections


def _size(n):
    if type(n) is not int or n <= 0:
        raise ValueError("Need at least one entry")


def ternary(n):
    """Reinterpret binary digits in base three."""
    _size(n)
    labels = [0]
    weight = 1
    while len(labels) < n:
        labels.extend([weight+x for x in labels[:n-len(labels)]])
        weight *= 3
    return tuple(labels)


def sphere(n):
    """First n points of a largest equal-norm class, without searching the cube."""
    _size(n)
    if n == 1:
        return (0,)
    r = 4+isqrt((n-1).bit_length()-1)
    q = 2
    while q**(r-2) < n*r:
        q += 1
    # counts[j][s] = number of j-digit strings with sum of squares s.
    counts = [[1]]
    for _ in range(r):
        row = [0]*(len(counts[-1])+(q-1)**2)
        for i, v in enumerate(counts[-1]):
            for a in range(q):
                row[i+a*a] += v
        counts.append(row)
    radius = counts[-1].index(max(counts[-1]))
    result = []
    for rank in range(n):
        s, point = radius, 0
        for j in reversed(range(r)):
            for a in range(q):
                rem = s-a*a
                count = counts[j][rem] if 0 <= rem < len(counts[j]) else 0
                if rank < count:
                    point = point*(2*q)+a
                    s = rem
                    break
                rank -= count
        result.append(point)
    start = result[0]
    return tuple(x-start for x in result)


@dataclass(frozen=True)
class Line:
    cells: int
    width: int
    addresses: tuple
    lamps: dict

    @property
    def slots(self):
        return self.cells*self.width

    def rows(self):
        x, y = [], []
        for k in range(self.cells):
            x.extend((k+1) % self.cells*self.width+i
                     for i in self.lamps.get(k, range(self.width)))
            y.extend((k-2) % self.cells*self.width+i for i in range(self.width))
        return tuple(x), tuple(y)

    def run(self, t, slot, repeats=2):
        """Replay the actual control sequence on one token."""
        if any(type(a) is not int or a < 0 for a in (t, slot, repeats)) or slot >= self.slots:
            raise ValueError("Invalid length, repeat count or slot")
        k, j = divmod(slot, self.width)
        same = range(self.width)
        for _ in range(repeats):
            for _ in range(t):
                j = self.lamps.get(k, same)[j]
                k = (k+1) % self.cells
            k = (k-2*t) % self.cells
            for _ in range(t):
                k = (k+1) % self.cells
                j = self.lamps.get(k, same)[j]
        return k*self.width+j


def compile_line(targets, labels=None):
    """Use a progression-free layout or audit explicitly supplied labels.

    Custom labels can fail. For such inputs call failures() before use.
    """
    targets = tuple(tuple(p) for p in targets)
    n = len(targets)
    _size(n)
    if labels is None:
        labels = min(ternary(n), sphere(n), key=max)
    labels = tuple(labels)
    if (len(labels) != n or any(type(i) is not int or i < 0 for i in labels)
            or len(set(labels)) != n):
        raise ValueError("Need one distinct nonnegative label per request")
    d = len(targets[0])
    m = 7*(2*max(labels)+1)
    addresses = tuple(7*i+2 for i in labels)
    lamps = {}
    for t, p in zip(addresses, targets):
        if (not d or len(p) != d or any(type(x) is not int or not 0 <= x < d for x in p)
                or len(set(p)) != d):
            raise ValueError("Need nonempty permutations of one size")
        a, b = _reflections(p)
        lamps[t] = lamps[t-1] = a
        lamps[m+1-t] = lamps[m-t] = b
    return Line(m, 2*d, addresses, lamps)


def failures(line):
    """Yield all (requested length, extra affected cell) without replay."""
    labels = set(line.addresses)
    for d in line.addresses:
        for t in line.addresses:
            u = 2*d-t
            if u != d and u in labels:
                a, b = line.lamps[t], line.lamps[line.cells+1-u]
                if any(a[b[i]] != b[a[i]] for i in range(line.width)):
                    yield d, (t-d) % line.cells


if __name__ == "__main__":
    for labels in (None, [0, 1, 2]):
        device = compile_line([(1, 0)]*3, labels)
        print(device.addresses, device.cells, "cells,", list(failures(device)), "unwanted effects")
