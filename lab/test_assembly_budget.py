"""Exact tests for Eight Plaques. Run py -3 -B lab/test_assembly_budget.py."""

from itertools import combinations, product
import unittest


def adjacent(i, j, height=2):
    return abs(i // height - j // height) + abs(i % height - j % height) == 1


def census(panel, limit):
    """All seated arrangements. Count components and reduce square boundaries over F2."""
    n = len(panel)
    edges = {}
    parent = {}
    basis = {}
    sizes = []
    images = []
    count = 0

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    contact = [(i, j) for i, j in combinations(range(n), 2) if adjacent(panel[i], panel[j])]
    layers = [[] for _ in range(n+1)]
    for row in product((-1, 0, 1), repeat=n):
        if all(row[i] * row[j] != -1 for i, j in contact):
            seated = frozenset((i, a) for i, a in enumerate(row) if a)
            layers[n-len(seated)].append(seated)
    for k in range(min(n, limit)+1):
        for v in layers[k]:
            parent[v] = v
            count += 1
        if k >= 1:
            for v in layers[k-1]:
                for a in v:
                    edges[v, a] = len(edges)
                    x, y = root(v), root(v - {a})
                    if x != y:
                        parent[x] = y
                        count -= 1
        if k >= 2:
            for v in layers[k-2]:
                for a, b in combinations(v, 2):
                    column = sum(1 << e for e in (edges[v, a], edges[v, b],
                                                   edges[v-{a}, b], edges[v-{b}, a]))
                    while column:
                        pivot = column.bit_length()-1
                        if pivot not in basis:
                            basis[pivot] = column
                            break
                        column ^= basis[pivot]

        cycles = len(edges) - len(parent) + count
        sizes.append((len(parent), len(edges), count, cycles))
        # Largest edge first. A pivot in an older prefix means the entire reduced
        # boundary is supported in that prefix. Those columns span the intersection.
        images.append(tuple(z - sum(p < e for p in basis) for _, e, _, z in sizes))
    return sizes, images


def schedule(order, pair=None):
    """Canonical lifts, except that a designated pair must be placed consecutively."""
    old = set(order)
    for i, cell in enumerate(order):
        before = [cell, order[i+1]] if i == pair else [cell]
        for v in sorted(old):
            if any(v == u or adjacent(v, u) for u in before):
                old.remove(v)
                yield v, 0
        yield cell, 1


def peak(order, moves):
    state = dict.fromkeys(order, -1)
    value = 0
    for p, a in moves:
        if state[p] != a-1 or any(a * b == -1 and adjacent(p, q) for q, b in state.items()):
            raise AssertionError("illegal stroke")
        state[p] = a
        value = max(value, sum(b == 0 for b in state.values()))
    if set(state.values()) != {1}:
        raise AssertionError("incomplete reversal")
    return value


def replay(order, script):
    """Check both sides of each actual swap by contact, without a frontier estimate."""
    current = list(order)
    value = peak(order, schedule(order))
    for n in script:
        i = int(n)-1
        word = list(schedule(current, i))
        left = word.index((current[i], 1))
        if word[left+1] != (current[i+1], 1):
            raise AssertionError("nonconsecutive pair")
        value = max(value, peak(order, word))
        word[left], word[left+1] = word[left+1], word[left]
        value = max(value, peak(order, word))
        current[i], current[i+1] = current[i+1], current[i]
    if current != list(reversed(order)):
        raise AssertionError("wrong final order")
    return value


class AssemblyBudget(unittest.TestCase):
    def test_complete_barcode(self):
        sizes, images = census(tuple(range(8)), 8)
        self.assertEqual([v for v, _, _, _ in sizes], [2,18,90,282,584,824,916,932,933])
        self.assertEqual([e for _, e, _, _ in sizes], [0,16,128,560,1520,2728,3448,3632,3648])
        self.assertEqual([c for _, _, c, _ in sizes], [2,2,18,9,13,1,1,1,1])
        bars = [(3, 4, 6), (3, 6, 1), (4, 5, 8), (5, 6, 36)]
        for j, ranks in enumerate(images):
            for i, rank in enumerate(ranks):
                self.assertEqual(rank, sum(n for a, b, n in bars if a <= i <= j < b))

    def test_every_proper_panel(self):
        for n in range(1, 8):
            for panel in combinations(range(8), n):
                sizes, images = census(panel, 5)
                self.assertEqual((sizes[-1][2], images[-1][-1]), (1, 0), panel)

    def test_sweep_scripts(self):
        order = tuple(range(8))
        self.assertEqual(peak(order, schedule(order)), 3)
        self.assertEqual(peak(order, schedule(order[::-1])), 3)
        self.assertEqual(replay(order, "1213214321543216543217654321"), 6)
        for missing, script in enumerate(("123214323543212654321", "121321432543212654321",
                                          "121321432154321654321", "121321432154321654321")):
            # Reflection through the center exchanges the orders. Reverse the swaps
            # after reflecting in order to start from the ascending order again.
            short = tuple(i for i in order if i != missing)
            self.assertLessEqual(replay(short, script), 5)
            self.assertLessEqual(replay(tuple(7-i for i in reversed(short)), script[::-1]), 5)
        for a in range(4):
            for b in range(4, 8):
                need = {v for v in order if v in (a,b) or adjacent(v,a) or adjacent(v,b)}
                self.assertGreaterEqual(len(need), 6)

    def test_regular_extensions(self):
        # Enumerate the regular sets used to propagate the large-panel obstruction.
        for m, n in [(1,7), (2,11)]:
            panel = range(m*n)
            near = [{w for w in panel if adjacent(v, w, m)} for v in panel]
            cols = [set(range(m*i, m*i+m)) for i in range(n)]
            t = 2*m*(m-1)+1
            signs = {}
            for group in combinations(panel, t+1):
                v = set(group)
                shadow = v.union(*(near[w] for w in v))
                if len(shadow-v) >= 2*m:
                    continue
                full = [i for i, col in enumerate(cols) if col <= v]
                clear = [i for i, col in enumerate(cols) if col.isdisjoint(shadow)]
                self.assertTrue(max(full) < min(clear) or max(clear) < min(full))
                side = max(full) < min(clear)
                for stone in v:
                    key = frozenset(v - {stone})
                    self.assertEqual(signs.setdefault(key, side), side)
            self.assertTrue(signs[frozenset(range(t))])
            self.assertFalse(signs[frozenset(range(m*n-t, m*n))])

    def test_tip_footprints(self):
        # Half-millimeter grid for the outer silhouette. Exact rational contractions.
        def wave(t):
            t = abs(t)
            return max(0, 3-t+min(t, 1)) if t < 4 else min(0, max(-3, 4-t, t-12))

        def inside(x, y, sign):
            return abs(x-sign*wave(y)) <= 15 and abs(y+sign*wave(x)) <= 15

        for sign in (-1, 1):
            for a, b in product(range(-36, 37), repeat=2):
                x, y = a/2, b/2
                if not inside(x, y, sign):
                    continue
                self.assertTrue(inside(y, x, -sign))
                mid = (x+y)/2
                for factor in (0, .25, .5, .75):
                    self.assertTrue(inside(mid+factor*(x-mid), mid+factor*(y-mid), sign))
                for u, v in ((32, 0), (0, 32), (32, 32)):
                    self.assertFalse(inside(x-u, y-v, sign))
            for u, v in ((32, 0), (0, 32)):
                self.assertTrue(any(inside(x, y, sign) and inside(x-u, y-v, -sign)
                                    for x, y in product(range(-18, 19), repeat=2)))


if __name__ == "__main__":
    unittest.main()
