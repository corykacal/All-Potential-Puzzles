"""Compare two planar extension tests, with and without the minima constraint.

Run with --full to include all 96,428 naturally labeled seven-stage orders.
Add --eight for all eight-stage orders up to isomorphism.
"""
from itertools import combinations, groupby, permutations, product
import sys
import unittest

if __package__:
    from .test_bare_diagrams import natural_orders, valid
else:
    from test_bare_diagrams import natural_orders, valid


class OrderMasks:
    """Each bit represents one complete linear order of the stages."""

    def __init__(self, n):
        self.orders = tuple(permutations(range(n)))
        self.all = (1 << len(self.orders)) - 1
        self.before = {(i, j): 0 for i, j in permutations(range(n), 2)}
        for k, order in enumerate(self.orders):
            bit = 1 << k
            for pair in combinations(order, 2):
                self.before[pair] |= bit

    def compare(self, p):
        """Return 2 if an antichain layout exists, 1 if only unrestricted, else 0."""
        extension = self.all
        forbidden = set()
        minima = [i for i, parents in enumerate(p) if not parents]
        for b, parents in enumerate(p):
            for a in parents:
                extension &= self.before[a, b]
                for x in range(len(p)):
                    if x in (a, b) or (a in p[x] and x in parents):
                        continue
                    # x is an outsider. The two orders must not BOTH
                    # place it between a and b.
                    forbidden.add(self.before[a, x] & self.before[x, b])
        reverse = [self.before[i, j] for i, j in permutations(minima, 2)]
        result = 0
        # Use unordered pairs, allowing both lists to coincide.
        while extension:
            first = extension & -extension
            second = extension
            extension ^= first
            for bad in forbidden:
                if first & bad:
                    second &= ~bad
                    if not second:
                        break
            if second:
                result = 1
                for direction in reverse:
                    if first & direction:
                        second &= ~direction
                if second:
                    witness = (self.orders[first.bit_length()-1],
                               self.orders[(second & -second).bit_length()-1])
                    if not valid(p, witness) or [i for i in witness[0] if i in minima] != [
                            i for i in reversed(witness[1]) if i in minima]:
                        raise AssertionError((p, witness))
                    return 2
        return result


def canonical(p):
    """Isomorphism invariant with exact canonical form within tied color classes."""
    vertices = range(len(p))
    succ = [{i for i in vertices if v in p[i]} for v in vertices]
    deg = [(len(p[v]), len(succ[v])) for v in vertices]

    def color(v):
        return deg[v], sorted(deg[x] for x in p[v]), sorted(deg[x] for x in succ[v])

    choices = []
    for _, tied in groupby(sorted(vertices, key=color), key=color):
        block = tuple(tied)
        a = block[0]
        if all(p[a] == p[i] and succ[a] == succ[i] for i in block):
            choices.append([block])
        else:
            choices.append(permutations(block))

    def word(group):
        seq = sum(group, ())
        return tuple(sum(1 << j for j, x in enumerate(seq) if x in p[i]) for i in seq)

    return min(map(word, product(*choices)))


def representatives(n):
    """Add a maximal stage over each downset, deduplicating after each size."""
    if n == 0:
        yield []
        return
    seen = set()
    for p in representatives(n-1):
        for bits in range(1 << (n-1)):
            down = {i for i in range(n-1) if (bits >> i) & 1}
            if all(p[i] <= down for i in down):
                q = p + [down]
                h = canonical(q)
                if h not in seen:
                    seen.add(h)
                    yield q


def count(n, generate=natural_orders):
    masks = OrderMasks(n)
    tally = [0, 0, 0]
    for parents in generate(n):
        tally[masks.compare(parents)] += 1
    return tally


class PlanarMinima(unittest.TestCase):
    def test_layouts(self):
        for n, total in enumerate([1, 2, 7, 40, 357], 1):
            self.assertEqual(count(n), [0, 0, total])
        self.assertEqual(count(6), [22, 0, 4802])
        if '--full' in sys.argv:
            self.assertEqual(count(7), [2424, 0, 94004])
        if '--eight' in sys.argv:
            self.assertEqual(count(8, representatives), [1426, 0, 15573])


if __name__ == '__main__':
    unittest.main(argv=[sys.argv[0]])
