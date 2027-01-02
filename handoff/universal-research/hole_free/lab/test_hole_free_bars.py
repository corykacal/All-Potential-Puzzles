"""Independent checks for research/hole_free_bars.md.

    python -B lab/test_hole_free_bars.py
"""

from itertools import combinations, product
import random
import unittest

if __package__:
    from . import hole_free_bars as B
else:
    import hole_free_bars as B


def steps(p):
    for k in range(len(p)):
        for d in (-1, 1):
            yield p[:k]+(p[k]+d,)+p[k+1:]


def parts(P):
    left, out = set(P), 0
    while left:
        out += 1
        stack = [left.pop()]
        while stack:
            for q in steps(stack.pop()):
                if q in left:
                    left.remove(q)
                    stack.append(q)
    return out


def euler(P):
    """Alternating count of all cubes of positions, each counted at its lowest corner."""
    total = 0
    for p in P:
        up = [k for k in range(len(p)) if p[:k]+(p[k]+1,)+p[k+1:] in P]
        for r in range(len(up)+1):
            for axes in combinations(up, r):
                corners = (tuple(v+(k in chosen) for k, v in enumerate(p))
                           for m in range(r+1) for chosen in combinations(axes, m))
                total += (-1)**r*all(c in P for c in corners)
    return total


def holes(rows, columns, rule):
    """Holes of one pair face, from its own Euler characteristic."""
    return parts(rule)-euler(set(rule))


class Bars(unittest.TestCase):
    def no_holes(self, machine):
        for i, j, rule in B.all_pairs(machine):
            self.assertEqual(holes(machine[0][i], machine[0][j], rule), 0, (i, j))
            self.assertEqual(B.loose_cells(machine[0][i], machine[0][j], rule), [])

    def compare(self, machine):
        """The new bars stay out of sight: same readings, same single steps."""
        n = len(machine[0])
        old, hidden = B.legal(machine), B.hide_islands(machine)
        self.no_holes(hidden)
        new = B.legal(hidden)
        fibre = {}
        for p in new:
            fibre.setdefault(p[:n], set()).add(p[n:])
        self.assertEqual(set(fibre), old)
        for p in old:                       # every fibre is a full box of settings
            choices = [sorted({w[k] for w in fibre[p]}) for k in range(len(hidden[0])-n)]
            self.assertEqual(fibre[p], set(product(*choices)))
            for q in steps(p):
                if q in old:
                    self.assertTrue(fibre[p] & fibre[q])
        self.assertEqual((parts(old), euler(old)), (parts(new), euler(new)))
        return len(hidden[0])-n

    def test_one_post(self):
        ring = ((3, 3), {(0, 1): set(product(range(3), repeat=2))-{(1, 1)}})
        self.assertEqual(self.compare(ring), 1)
        sizes, rules = B.hide_islands(ring)
        self.assertEqual((sizes, len(B.legal((sizes, rules)))), ((3, 3, 2), 12))

    def test_random_machines(self):
        rng = random.Random(1)
        used = []
        for _ in range(150):
            sizes = tuple(rng.randint(3, 5) for _ in range(rng.choice((2, 3))))
            rules = {}
            for i, j in combinations(range(len(sizes)), 2):
                rules[i, j] = {p for p in product(range(sizes[i]), range(sizes[j]))
                               if rng.random() < .8}
            used.append(self.compare((sizes, rules)))
        self.assertGreater(max(used), 2)
        self.assertGreater(len(set(used)), 3)

    def test_commuting_rings(self):
        for d in range(1, 4):
            pairs = list(combinations(range(d), 2))
            for bits in range(1 << len(pairs)):
                missing = [p for k, p in enumerate(pairs) if bits >> k & 1]
                machine = B.ring_bars(d, missing)
                self.assertEqual(len(machine[0]), 3*d)
                self.no_holes(machine)
                P = B.legal(machine)
                cliques = [c for r in range(d+1) for c in combinations(range(d), r)
                           if not any(set(m) <= set(c) for m in missing)]
                self.assertEqual(len(P), sum(7**len(c)*5**(d-len(c)) for c in cliques))
                self.assertEqual(parts(P), 1)
                self.assertEqual(euler(P), sum((-1)**len(c) for c in cliques))

    def test_base_arc(self):
        P = B.legal(B.ring_bars(1))
        base = {p for p in P if p[1] == 0}
        self.assertEqual((len(P), len(base)), (12, 5))
        self.assertEqual((parts(base), euler(base), euler(P)), (1, 1, 0))


if __name__ == "__main__":
    unittest.main()
