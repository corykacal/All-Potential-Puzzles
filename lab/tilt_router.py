"""Single-ball full-tilt permutation routers. Uppercase increases an axis.

python -B lab/tilt_router.py
"""
from collections import deque
from dataclasses import dataclass
from math import isqrt


MOVES = "XxYyZz"
MACROS = ("ZYXZyxzy", "zYXzyxZy")
PAD = ("pad",)
CAP = ("cap",)
PHASES = (PAD, CAP) + tuple(
    (kind, bit, j) for bit in range(2)
    for kind, count in (("bend", 7), ("pocket", 6))
    for j in range(1, count+1))


def _permutation(perm, n):
    p = tuple(perm)
    if (n < 1 or len(p) != n or any(type(i) is not int for i in p)
            or set(p) != set(range(n))):
        raise ValueError("Expected a permutation on the specified nonempty range")
    return p


def edge_layers(k, perm):
    """Decompose the k-regular input-row/output-column multigraph.

    Each input index i gets one color. Ties in the augmenting search are
    settled by first appearance of the output column, then source index.
    """
    if type(k) is not int or k < 1:
        raise ValueError("The array side must be a positive integer")
    perm = _permutation(perm, k*k)
    edges = [{} for _ in range(k)]
    for i, dest in enumerate(perm):
        edges[i//k].setdefault(dest % k, deque()).append(i)
    colors = [None]*(k*k)
    for layer in range(k):
        # One perfect matching by alternating paths. Distinguish parallel
        # edges only when removing the matching, to keep searches small.
        left = [-1]*k
        right = [-1]*k
        for root in range(k):
            queue, parent = deque([root]), {}
            free = None
            while queue and free is None:
                row = queue.popleft()
                for col in edges[row]:
                    if col in parent:
                        continue
                    parent[col] = row
                    if right[col] < 0:
                        free = col
                        break
                    queue.append(right[col])
            if free is None:
                raise AssertionError("No perfect matching in regular graph")
            while free >= 0:
                row = parent[free]
                right[free] = row
                free, left[row] = left[row], free
        for row, col in enumerate(left):
            colors[edges[row][col].popleft()] = layer
            if not edges[row][col]:
                del edges[row][col]
    return tuple(colors)


def router(k, perm, pitch=2):
    """One-pass slab. Return the five vertices of each ZYXZ path."""
    if type(pitch) is not int or pitch < 2:
        raise ValueError("Use an integer pitch of at least two")
    perm = tuple(perm)
    layers = edge_layers(k, perm)
    paths = []
    for i, dest in enumerate(perm):
        x, y = (pitch*a for a in divmod(i, k))
        u, v = (pitch*(k+a) for a in divmod(dest, k))
        z = pitch*(1+layers[i])
        paths.append(((x, y, 0), (x, y, z), (x, v, z), (u, v, z),
                      (u, v, pitch*(k+1))))
    return tuple(paths)


def carve(paths):
    """Open the lattice segments, including their endpoints."""
    cells = set()
    for path in paths:
        for a, b in zip(path, path[1:]):
            axes = [j for j in range(3) if a[j] != b[j]]
            if len(axes) != 1:
                raise ValueError("Each leg must be a nonzero axis segment")
            axis, = axes
            lo, hi = sorted((a[axis], b[axis]))
            for t in range(lo, hi+1):
                cells.add(a[:axis]+(t,)+a[axis+1:])
    return cells


def step(p, move):
    j = MOVES.index(move)
    a = j//2
    return p[:a]+(p[a]+(1 if j % 2 == 0 else -1),)+p[a+1:]


def slide(cells, p, move):
    """Replay from the open set alone. A turn in mid-slide is impossible."""
    if p not in cells:
        raise ValueError("A ball must start on an open cell")
    while (q := step(p, move)) in cells:
        p = q
    return p


def transition(phase, move):
    """Return next phase and an optional emitted permutation index."""
    if move not in MOVES or len(move) != 1:
        raise ValueError("Use one of XxYyZz")
    if phase == PAD:
        if move in "Zz":
            return ("bend", int(move == "z"), 1), None
        return (CAP if move == "Y" else PAD), None
    if phase == CAP:
        return (PAD if move == "y" else CAP), None
    kind, bit, j = phase
    word = MACROS[bit]
    if kind == "pocket":
        return (("bend", bit, j+1) if move == word[j] else phase), None
    if move == word[j-1].swapcase():
        if j == 1:
            return ("bend", 1-bit, 1), None
        return ("pocket", bit, j-1), None
    if j == 7 and move in "yY":
        return (PAD if move == "y" else CAP), bit
    if move == word[j]:
        return ("bend", bit, j+1), None
    if move == word[j].swapcase():
        return ("pocket", bit, j), None
    return phase, None


def decode(moves):
    """Recover the completed bits and residual phase from any command word."""
    phase, bits = PAD, []
    for move in moves:
        phase, bit = transition(phase, move)
        if bit is not None:
            bits.append(bit)
    return tuple(bits), phase


@dataclass(frozen=True)
class Board:
    permutations: tuple
    paths: tuple
    cells: frozenset

    @property
    def pads(self):
        return tuple(path[0] for path in self.paths[0])

    def position(self, i, phase):
        if phase in (PAD, CAP):
            x, y, _ = self.paths[0][i][0]
            return x, y+(9 if phase == CAP else 0), 0
        kind, bit, j = phase
        p = self.paths[bit][i][j]
        if kind == "pocket":
            return step(p, MACROS[bit][j].swapcase())
        return p

    def audit(self):
        """Check all 168n physical transitions and the distinct state map."""
        n = len(self.permutations[0])
        seen = set()
        for i in range(n):
            for phase in PHASES:
                p = self.position(i, phase)
                if p in seen:
                    raise AssertionError(("ambiguous stop", i, phase, p))
                seen.add(p)
                for move in MOVES:
                    after, bit = transition(phase, move)
                    j = i if bit is None else self.permutations[bit][i]
                    expected = self.position(j, after)
                    actual = slide(self.cells, p, move)
                    if actual != expected:
                        raise AssertionError((i, phase, move, actual, expected))
        return len(seen)*len(MOVES)


def binary_router(first, second):
    """Compile two permutations to one reusable board. No dummy pads."""
    first = tuple(first)
    n = len(first)
    perms = _permutation(first, n), _permutation(second, n)
    k = isqrt(n-1)+1
    both, cells = [], set()
    for bit, perm in enumerate(perms):
        sign = 1-2*bit
        levels = edge_layers(k, perm+tuple(range(n, k*k)))
        paths = []
        for i, dest in enumerate(perm):
            x, y = (12*a for a in divmod(i, k))
            r, c = divmod(dest, k)
            u, v = 12*(k+r), 12*(k+c)
            a, b = 12*r, 12*c
            side = b+4+4*bit
            z = sign*4*(1+levels[i])
            w = sign*4*(k+1+(r+c) % k)
            path = ((x, y, 0), (x, y, z), (x, v, z), (u, v, z),
                    (u, v, w), (u, side, w), (a, side, w),
                    (a, side, 0), (a, b, 0))
            paths.append(path)
            for j in range(1, 7):
                cells.add(step(path[j], MACROS[bit][j].swapcase()))
            cells.add((a, b+9, 0))
        both.append(tuple(paths))
        cells.update(carve(paths))
    # Join all input stems between the pad plane and the first bend.
    # As in tilt_space.py the added crossings create no accessible stops.
    cells.update((t, 0, 2) for t in range(12*((n-1)//k)+1))
    for r in range((n-1)//k+1):
        cells.update((12*r, t, 2) for t in range(12*(min(k, n-r*k)-1)+1))
    return Board(perms, tuple(both), frozenset(cells))


if __name__ == "__main__":
    for n in (1, 4, 16, 64, 256):
        board = binary_router([(i+1) % n for i in range(n)], reversed(range(n)))
        print(f"{n:3} pads, {len(board.cells):6} open cells, "
              f"{board.audit():5} checked moves")
