"""Replace parts on branched or circular tracks by rows of straight bars.

A machine is given by its tracks and by the pairs of positions that do not fit together.
Every track is a finite graph. The program lists the straight bars that replace it, their
places, and all contacts. See research/universal/branched_tracks.md.

    python -B lab/branched_tracks.py            a token on a ring of four rooms
    python -B lab/branched_tracks.py 3 01 12 20 a ring of three rooms, six bars
"""
import sys
from itertools import combinations

NAMES = "SLRN"


class Machine:
    """`tracks[i] = (n, edges)`. `apart[i, j]` with i < j holds the pairs that do not fit.
    `closed[i]` holds the positions that part i can never take."""

    def __init__(self, tracks, apart=None, closed=None):
        self.tracks = [(n, [tuple(e) for e in edges]) for n, edges in tracks]
        self.apart = {k: set(v) for k, v in (apart or {}).items()}
        self.closed = {k: set(v) for k, v in (closed or {}).items()}


def has_triangle(n, edges):
    near = {frozenset(e) for e in edges}
    return any(all(frozenset(p) in near for p in combinations(t, 2))
               for t in combinations(range(n), 3))


def cells(n, edges, split):
    """The vertices of the row graph with the old positions that each of them demands,
    and the pairs of row vertices that are joined."""
    ends = [(v,) for v in range(n)]
    if not split:
        return ends, {frozenset(e) for e in edges}
    joined = set()
    for u, v in edges:
        joined |= {frozenset((u, len(ends))), frozenset((v, len(ends)))}
        ends.append((u, v))
    return ends, joined


class Bars:
    """`bars[b] = (part, ends)`, `places[b]` is the range of places of bar b, and `contacts`
    lists the pairs ((bar, place), (bar, place)) that may not occur together."""

    def __init__(self, machine, split=None):
        self.bars, self.places, self.contacts, self.rows = [], [], [], []
        for i, (n, edges) in enumerate(machine.tracks):
            cut = has_triangle(n, edges) if split is None else split
            ends, joined = cells(n, edges, cut)
            size, first = len(ends), len(self.bars)
            self.rows.append(range(first, first + size))
            for k, demand in enumerate(ends):
                top = 2 if k == size - 1 else 3
                if machine.closed.get(i, set()) & set(demand):
                    top -= 1
                self.bars.append((i, demand))
                self.places.append(range(max(0, 2 - k), top + 1))
            for k in range(size - 1):
                self.contacts.append(((first + k, 2), (first + k + 1, 1)))
            for k in range(size - 2):
                self.contacts.append(((first + k, 2), (first + k + 2, 0)))
            for k, l in combinations(range(size), 2):
                if frozenset((k, l)) not in joined:
                    self.contacts.append((self.inside(first + k), self.inside(first + l)))
        for (i, j), pairs in machine.apart.items():
            for a in self.rows[i]:
                for b in self.rows[j]:
                    if any((v, w) in pairs for v in self.bars[a][1] for w in self.bars[b][1]):
                        self.contacts.append((self.inside(a), self.inside(b)))

    def inside(self, b):
        """The bar together with the place at which it is in."""
        last = b == self.rows[self.bars[b][0]][-1]
        return b, 2 if last else 3


def show(bars):
    for b, (part, ends) in enumerate(bars.bars):
        last = bars.inside(b)[1]
        line = "".join(f" {'N' if p == last else NAMES[p]}" if p in bars.places[b] else "  "
                       for p in range(4))
        print(f"bar {b}  part {part}  demands {' and '.join(map(str, ends)):8}{line}")
    print(f"{len(bars.bars)} bars, {sum(map(len, bars.places))} places, "
          f"{len(bars.contacts)} contacts")
    for (a, p), (b, q) in bars.contacts:
        name = lambda b, p: f"bar {b} at {'N' if p == bars.inside(b)[1] else NAMES[p]}"
        print("  never", name(a, p), "with", name(b, q))


if __name__ == "__main__":
    words = sys.argv[1:] or ["4", "01", "12", "23", "30"]
    show(Bars(Machine([(int(words[0]), [tuple(map(int, e)) for e in words[1:]])])))
