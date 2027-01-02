"""Two finite controls realizing any list of permutations. See research/words/power_tape.md.

Traversal order: X then Y. A query runs X^t Y^t (XY)^(-t) twice.
Each cell on the torus holds two copies of the target set, interleaved.
"""
from dataclasses import dataclass


def _reflections(p):
    """On each doubled cycle reflect at zero and across the first edge."""
    a, b = [None]*(2*len(p)), [None]*(2*len(p))
    for i in range(len(p)):
        if a[2*i] is not None:
            continue
        cycle = []
        j = i
        while True:
            cycle.extend((2*j, 2*j+1))
            j = p[j]
            if j == i:
                break
        for k, x in enumerate(cycle):
            a[x] = cycle[-k]
            b[x] = cycle[1-k]
    return tuple(a), tuple(b)


def _lamp_table(centers, side):
    lamps = {}
    for (x, y), action in centers.items():
        for i in (x-1, x):
            for j in (y-1, y):
                key = (i % side, j % side)
                if key in lamps:
                    raise ValueError("Overlapping squares")
                lamps[key] = action
    return lamps


@dataclass(frozen=True)
class Tape:
    side: int
    width: int
    addresses: tuple
    lamps: dict

    @property
    def slots(self):
        return self.side**2*self.width

    def rows(self):
        """Materialize the two permutations in row-major order, letter innermost."""
        first, second = [], []
        m, w = self.side, self.width
        for y in range(m):
            for x in range(m):
                act = self.lamps.get((x, y), range(w))
                first.extend((m*y+(x+1)%m)*w+z for z in act)
                second.extend((m*((y+1)%m)+(x-1)%m)*w+z for z in range(w))
        return tuple(first), tuple(second)

    def run(self, t, slot, repeats=2):
        """Replay the moves at one slot directly, with no endpoint shortcuts."""
        if any(type(x) is not int or x < 0 for x in (t, slot, repeats)) or slot >= self.slots:
            raise ValueError("Need a nonnegative length and repeat count and a valid slot")
        m, w = self.side, self.width
        cell, z = divmod(slot, w)
        y, x = divmod(cell, m)
        identity = range(w)
        for _ in range(repeats):
            for _ in range(t):
                z = self.lamps.get((x, y), identity)[z]
                x = (x+1) % m
            x, y = (x-t) % m, (y+t) % m
            for _ in range(t):
                # Undo Y then X. The lamp is an involution at the predecessor.
                y = (y-1) % m
                z = self.lamps.get((x, y), identity)[z]
        return cell*w + z


def compile_tape(targets, *, periodic=False):
    """Input each permutation by the destinations of letters 0 through d-1.

    With periodic=True, length 6*i+3 reads entry i mod n for every i >= 0.
    Otherwise the shorter addresses 3*i+5 cover 0 <= i < n.
    """
    targets = tuple(tuple(p) for p in targets)
    if not targets or not targets[0]:
        raise ValueError("Need a nonempty list of nonempty permutations")
    d, n = len(targets[0]), len(targets)
    side = 6*n if periodic else 6*n+5
    addresses = tuple((6*i+3 if periodic else 3*i+5) for i in range(n))
    centers = {}
    for t, p in zip(addresses, targets):
        if (len(p) != d or any(type(j) is not int or j < 0 or j >= d for j in p)
                or len(set(p)) != d):
            raise ValueError("Need permutations of the same degree")
        centers[t, 1], centers[0, t] = _reflections(p)
    return Tape(side, 2*d, addresses, _lamp_table(centers, side))


if __name__ == "__main__":
    tape = compile_tape([(1, 0, 2), (0, 2, 1)])
    print(tape.slots, "slots,", len(tape.lamps), "marked sites")
    for t in tape.addresses:
        print(t, [tape.run(t, i) for i in range(tape.width)])
