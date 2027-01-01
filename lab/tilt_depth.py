"""Compile any two maps to a connected d-dimensional tilt maze in 2d moves.

Axes are signed integers, numbered from one. Example from the repository root:
python -B lab/tilt_depth.py 1,0 2,0 0,2 --dimension 3
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction


def commands(d, bit):
    if d < 2 or bit not in (0, 1):
        raise ValueError("Expected dimension >= 2 and a bit")
    first = (1-2*bit, *range(2, d+1))
    return first+tuple(-a for a in first)


def decode(d, word):
    """Return completed letters and whether the point is on a marked cell."""
    bits = []
    stage, blind = 0, None
    for a in word:
        if type(a) is not int or not 1 <= abs(a) <= d:
            raise ValueError("Bad axis")
        if blind:
            if a == blind[0]:
                stage, blind = blind[1], None
        elif stage == 0:
            if abs(a) == 1:
                bit, stage = int(a < 0), 1
            elif a == d:
                blind = (-d, 0)
        else:
            seq = commands(d, bit)
            if a == seq[stage]:
                stage += 1
            elif a == -seq[stage]:
                blind = (seq[stage], stage+1)
            elif a == -seq[stage-1]:
                if stage == 1:
                    bit = 1-bit
                else:
                    blind = (seq[stage-1], stage)
        if stage == 2*d:
            bits.append(bit)
            stage = 0
    return tuple(bits), stage == 0 and blind is None


def _side(n, d):
    lo, hi = 0, n
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**(d-1) < n:
            lo = mid
        else:
            hi = mid
    return hi


def _pad(i, k, d):
    row = tuple(4*(1+i//k**j % k) for j in range(d-1))
    return row+(row[0],)


def _balance(buckets, high, groups, j, k):
    """Cyclic relabeling via the product bound in the note."""
    width, scale = 6*k, 3*k**(j-1)
    potential = defaultdict(lambda: [Fraction(1)]*width)
    for entries in buckets.values():
        weight, count = Counter(), Counter()
        for e in entries:
            for g in groups[e]:
                count[g] += 1
                weight[g, high[e][j]] += 1
        # Divide by the expected multiplier, then minimize the actual sum.
        for g, m in count.items():
            den = Fraction(width*scale+m, width*scale)
            potential[g] = [x/den for x in potential[g]]

        def score(shift):
            return sum(w*potential[g][(c+shift) % width]
                       for (g, c), w in weight.items())

        shift = min(range(width), key=score)
        for (g, c), w in weight.items():
            potential[g][(c+shift) % width] *= Fraction(scale+w, scale)
        for e in entries:
            high[e][j] = (high[e][j]+shift) % width


def _labels(table, pads, k, d, force_balance=False):
    """Return the high corner of each path. Coordinates here are zero-based."""
    high = {(i, b): [None]*d for i in range(len(table)) for b in (0, 1)}
    for j in range(d-1, 0, -1):
        buckets = defaultdict(list)
        for e, point in high.items():
            buckets[tuple(point[j+1:])].append(e)
        for entries in buckets.values():
            if j == 1:
                for c, e in enumerate(entries):
                    high[e][j] = c
                continue
            by_target = defaultdict(list)
            for i, bit in entries:
                by_target[table[i][bit]].append((i, bit))
            loads = [0]*(6*k)
            used = defaultdict(set)
            limit = k**(j-1)
            for dest, requests in by_target.items():
                forbidden = used[pads[dest][:j-1]]
                for start in range(0, len(requests), limit):
                    block = requests[start:start+limit]
                    c = min((u for u in range(6*k) if u not in forbidden),
                            key=loads.__getitem__)
                    forbidden.add(c)
                    loads[c] += len(block)
                    for e in block:
                        high[e][j] = c
            if max(loads) > 3*limit:
                raise AssertionError("Suffix bound failed")
        if j == d-1:
            continue
        groups = {e: [(l, pads[e[0]][l+1:], tuple(h[j+1:l]))
                      for l in range(j+1, d)] for e, h in high.items()}

        def worst():
            return max(Counter((g, high[e][j]) for e in groups
                               for g in groups[e]).values())

        if force_balance or worst() > 32*d*k**j:
            _balance(buckets, high, groups, j, k)
            if worst() > 32*d*k**j:
                raise AssertionError("Mixed-group bound failed")

    used = defaultdict(set)
    for (i, bit), h in high.items():
        blocked = [used[bit, l, pads[i][l+1:], tuple(h[1:l])]
                   for l in range(1, d)]
        c = 0
        while any(c in group for group in blocked):
            c += 1
        for group in blocked:
            group.add(c)
        h[0] = c
    return {e: tuple(-4*(1+u) if j == 0 and e[1] else 4*(k+1+u)
                     for j, u in enumerate(h)) for e, h in high.items()}


def shift(p, a):
    j = abs(a)-1
    return p[:j]+(p[j]+(1 if a > 0 else -1),)+p[j+1:]


def slide(free, p, a):
    """Maximal travel by single-cell steps, independent of the decoder."""
    while (q := shift(p, a)) in free:
        p = q
    return p


@dataclass
class Maze:
    d: int
    pads: tuple
    paths: dict
    caps: dict
    segments: tuple

    def cells(self):
        result = set()
        for p, q in self.segments:
            j, = [i for i in range(self.d) if p[i] != q[i]]
            for v in range(min(p[j], q[j]), max(p[j], q[j])+1):
                result.add(p[:j]+(v,)+p[j+1:])
        return result

    def audit(self):
        """Check every signed tilt from every turn, pad and blind end."""
        free, expected = self.cells(), {}
        axes = tuple(a for j in range(1, self.d+1) for a in (j, -j))

        def require(p, moves):
            row = {a: moves.get(a, p) for a in axes}
            if p not in free or expected.setdefault(p, row) != row:
                raise AssertionError(("conflicting roles", p))

        for i, p in enumerate(self.pads):
            cap = self.caps[p, -self.d]
            require(p, {1: self.paths[i, 0][1], -1: self.paths[i, 1][1],
                        self.d: cap})
            require(cap, {-self.d: p})
        for (i, bit), path in self.paths.items():
            seq = commands(self.d, bit)
            for j in range(1, len(seq)):
                back = (self.paths[i, 1-bit][1] if j == 1 else
                        self.caps[path[j], seq[j-1]])
                cap = self.caps[path[j+1], seq[j]]
                require(path[j], {-seq[j-1]: back, -seq[j]: cap,
                                  seq[j]: path[j+1]})
                require(cap, {seq[j]: path[j+1]})
        for p, row in expected.items():
            for a, q in row.items():
                actual = slide(free, p, a)
                if actual != q:
                    raise AssertionError(("wrong slide", p, a, q, actual))
        return len(expected)*len(axes)


def compile_maze(table, d=3, *, force_balance=False):
    """Table rows list zero-based successors for bit zero and bit one."""
    n = len(table)
    if (type(d) is not int or d < 2 or not n or
            any(len(row) != 2 or any(type(i) is not int or not 0 <= i < n
                                     for i in row) for row in table)):
        raise ValueError("Use d >= 2 and a nonempty valid binary table")
    k = _side(n, d)
    pads = tuple(_pad(i, k, d) for i in range(n))
    high = _labels(table, pads, k, d, force_balance)
    paths, segments = {}, set()
    caps = {(p, -d): shift(p, d) for p in pads}
    for (i, bit), h in high.items():
        source, dest = pads[i], pads[table[i][bit]]
        path = tuple(h[:j]+source[j:] for j in range(d))
        path += tuple(dest[:j]+h[j:] for j in range(d+1))
        paths[i, bit] = path
        segments.add((source, path[1]))
        for j, a in enumerate(commands(d, bit)[1:], 1):
            key = path[j+1], a
            cap = shift(path[j], -a)
            choose = min if a > 0 else max
            caps[key] = choose(cap, caps.get(key, cap))
    for (p, _), cap in caps.items():
        segments.add((p, cap))
    # A connected open set. No reachable stop touches these extra cells.
    for p in pads:
        point = (4*k+2,)+p[1:]
        for j in range(1, d):
            if point[j] != 4:
                q = point[:j]+(4,)+point[j+1:]
                segments.add((point, q))
                point = q
    return Maze(d, pads, paths, caps, tuple(sorted(segments)))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("rows", nargs="*", help="two targets per state, e.g. 1,0")
    cli.add_argument("--dimension", type=int, default=3)
    cli.add_argument("--segments", action="store_true")
    args = cli.parse_args()
    table = [tuple(map(int, r.split(","))) for r in args.rows] or [(1, 0), (2, 0), (0, 2)]
    maze = compile_maze(table, args.dimension)
    print("Pads", maze.pads)
    print("Open cells", len(maze.cells()), "checked moves", maze.audit())
    for b in (0, 1):
        print(b, commands(maze.d, b))
    if args.segments:
        for p, q in maze.segments:
            print(*p, *q)
