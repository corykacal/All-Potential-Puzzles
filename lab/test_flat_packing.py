"""Checks for binary settings, a punctured chain partition, and parallel paths."""
from collections import Counter
from itertools import combinations, product
from math import comb
import unittest

if __package__:
    from .flat_orders import direct_orders, embeds, _pivots
else:
    from flat_orders import direct_orders, embeds, _pivots


def bundle(lengths, shortcut):
    """Simple paths share exactly their endpoints 0 and 1."""
    paths = []
    first = 2
    for length in lengths:
        route = [0, *range(first, first+length-1), 1]
        first += length-1
        paths.append([(1 << a) | (1 << b) for a, b in zip(route, route[1:])])
    edges = [e for p in paths for e in p]+([3] if shortcut else [])
    h = len(paths)//2
    rows = []
    for path in paths[:h]:
        rows.extend([e, path[-1]] for e in path[:-1])
    for i, path in enumerate(paths[h:]):
        tail = ([3] if shortcut else [])+([paths[i][-1]] if i < h else [])
        rows.extend([e, *tail] for e in path)
    return edges, [r+[e for e in edges if e not in r] for r in rows]


def repairs(c):
    """Exceptional product. A coordinate is 0,...,c-1 on the chain or c at S."""
    k = 2*c-2
    start = [(0,)*j+(c,)*(k-j) for j in range(c)]
    yield start[::-1]
    for j in range(1, c):
        vacancy = list(start[j])
        for step, added in enumerate(range(k-1, j-1, -1)):
            axis = step if step < j else k-1
            assert vacancy[axis] == 0 and vacancy[added] == c
            tail = [(*vacancy[:axis], x, *vacancy[axis+1:]) for x in range(1, c)]
            vacancy[added] = 0
            if step < j:
                vacancy[axis] = 1
            yield [tuple(vacancy), *tail]
        assert vacancy == [1]*j+[0]*(k-j)


def punctured(c):
    k = 2*c-2
    used = {(0,)*k}
    axes = {}
    for chain in repairs(c):
        used.update(chain)
        # All but the incoming point lie on one axis line of this block.
        before = tuple(v == c for v in chain[-1])
        if chain[-1] != (c,)*k:
            axes[before] = next(i for i in range(k) if chain[1][i] != chain[-1][i])
        yield chain
    for base in product(range(c+1), repeat=k):
        if base in used:
            continue
        if c not in base:
            stairs = [(1,)*j+(0,)*(k-j-1)+(base[-1],) for j in range(c)]
            if base in stairs:
                if base == stairs[0]:
                    yield stairs
                continue
            axis = k-1
        else:
            # In any modified block only one internal line needs repair.
            block = tuple(v == c for v in base)
            axis = axes.get(block, block.index(False))
        if base[axis] == 0:
            yield [(*base[:axis], x, *base[axis+1:]) for x in range(c)]


def packing(n, greedy=False):
    """Yield a core and its three extensions. Labels run from 1 to n-1."""
    r = (n+1)//2
    used = set()

    def reserve(core, tips):
        here = {core}
        here.update((core-{a}) | {b} for a in core for b in tips)
        if used.isdisjoint(here):
            used.update(here)
            return True
        return False

    for j in range((r-1)//3+1):
        tips = tuple(range(3*j+1, 3*j+4))
        free = n-4-3*j
        pool = list(combinations(range(3*j+4, n), r-1-3*j))
        groups = Counter(sum(u) % max(1, free) for u in pool)
        selected = groups.most_common(1)[0][0]
        for u in pool:
            if sum(u) % max(1, free) == selected:
                core = frozenset(range(1, 3*j+1)).union(u)
                assert reserve(core, tips)
                yield core, tips
    if greedy:
        for core in combinations(range(1, n), r-1):
            core = frozenset(core)
            if core in used:
                continue
            for tips in combinations([x for x in range(1, n) if x not in core], 3):
                if reserve(core, tips):
                    yield core, tips
                    break


class Packing(unittest.TestCase):
    def test_two_positions(self):
        # For a row S count its covered (linear functional, element) pairs.
        for bits in range(1, 5):
            columns = range(1, 1 << bits)
            for mask in range(1, 1 << len(columns)):
                s = [e for e in columns if mask >> (e-1) & 1]
                hits = sum(all((a & v).bit_count() % 2 for v in s)
                           for a in range(1 << bits))
                self.assertLessEqual(hits*len(s), 1 << (bits-1))

    def test_detent_repair(self):
        for c in range(3, 15):
            k = 2*c-2
            seen = set()
            for chain in repairs(c):
                self.assertEqual(len(chain), c)
                for a, b in zip(chain, chain[1:]):
                    self.assertTrue(all(x == y or x == 0 or x < y < c
                                        for x, y in zip(a, b)))
                for point in chain:
                    self.assertNotIn(point, seen)
                    seen.add(point)
            self.assertEqual({p for p in seen if c not in p},
                             {(1,)*j+(0,)*(k-j) for j in range(1, c)})
        # One factor is the 2-label Boolean lattice with its 3-chain and singleton.
        labels = [0, 1, 3, 2]
        all_masks = []
        for chain in punctured(3):
            masks = [sum(labels[v] << (2*i) for i, v in enumerate(p)) for p in chain]
            self.assertEqual(len(masks), 3)
            self.assertTrue(all((a & b) == a for a, b in zip(masks, masks[1:])))
            all_masks.extend(masks)
        self.assertEqual(sorted(all_masks), list(range(1, 256)))

    def test_six_labels(self):
        certificate = [
            (7, 15, 47), (1, 3, 11), (8, 13, 61), (9, 41, 57), (25, 29, 31),
            (5, 53, 63), (20, 21, 23), (33, 37, 45), (16, 17, 49), (2, 19, 27),
            (4, 28, 60), (12, 14, 62), (10, 26, 30), (24, 56, 59), (18, 22, 55),
            (6, 38, 39), (34, 35, 43), (48, 50, 51), (36, 52, 54), (40, 44, 46),
            (32, 42, 58)]
        self.assertEqual(sorted(v for c in certificate for v in c), list(range(1, 64)))
        for a, b, c in certificate:
            self.assertEqual((a & b, b & c), (a, b))

    def test_parallel(self):
        for lengths in ((2,), (2, 2), (2, 3), (2, 2, 2), (2, 3, 4), (2,)*6, (3,)*4):
            for shortcut in (False, True):
                edges, rows = bundle(lengths, shortcut)
                target = sum(x-1 for x in lengths)+(len(lengths)+1)//2
                self.assertEqual(len(rows), target)
                # Every functional on graph columns comes from a cut.
                for cut in range(0, 1 << max(edges).bit_length(), 2):
                    expected = {e for e in edges if (cut & e).bit_count() == 1}
                    seen = set()
                    for row in rows:
                        for e in row:
                            if e not in expected:
                                break
                            seen.add(e)
                    self.assertEqual(expected, seen)
                if len(edges) <= 7:
                    self.assertTrue(embeds(edges, rows))
                    self.assertEqual(len(direct_orders(edges)), target)

    def test_blocks(self):
        for n in range(6, 15):
            r = (n+1)//2
            positions = {frozenset(s): i for i, s in
                         enumerate(combinations(range(1, n), r-1))}
            blocks = list(packing(n, True))
            seen = set()
            for core, tips in blocks:
                # Compute each boundary column from all its facets, including the core.
                supports = []
                for x in tips:
                    face = core | {x}
                    supports.append(sum(1 << positions[face-{i}] for i in face))
                union = supports[0] | supports[1] | supports[2]
                self.assertEqual(union.bit_count(), 3*r-2)
                self.assertEqual(supports[0] & supports[1] & supports[2],
                                 1 << positions[core])
                here = {1 << j for j in range(union.bit_length()) if union >> j & 1}
                self.assertTrue(seen.isdisjoint(here))
                seen.update(here)
                self.assertEqual(len(_pivots([*here, *supports])), len(here))
            d = comb(n-1, r-1)
            self.assertLessEqual(len(seen), d)
            self.assertEqual(d+len(blocks), [11, 22, 37, 72, 130, 258, 475, 947, 1760][n-6])


if __name__ == '__main__':
    unittest.main()
