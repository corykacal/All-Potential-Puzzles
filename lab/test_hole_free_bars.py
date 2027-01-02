"""Independent checks for research/universal/hole_free_bars.md.

    python -B lab/test_hole_free_bars.py
"""

from itertools import combinations, product
import random
import unittest

if __package__:
    from . import hole_free as H, hole_free_bars as B
else:
    import hole_free as H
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


def cubes(P):
    """All cubes of positions as (lowest corner, moving bars), sorted by dimension."""
    n = len(next(iter(P)))
    out = [[] for _ in range(n+1)]
    for p in P:
        up = [k for k in range(n) if p[:k]+(p[k]+1,)+p[k+1:] in P]
        for r in range(len(up)+1):
            for axes in combinations(up, r):
                if all(tuple(v+(k in chosen) for k, v in enumerate(p)) in P
                       for m in range(r+1) for chosen in combinations(axes, m)):
                    out[r].append((p, axes))
    return out


def euler(P):
    return sum((-1)**r*len(row) for r, row in enumerate(cubes(P))) if P else 0


def rank(rows):
    """Rank of a matrix over the field with two elements, rows given as integers."""
    pivots = {}
    for row in rows:
        while row:
            top = row.bit_length()
            if top not in pivots:
                pivots[top] = row
                break
            row ^= pivots[top]
    return len(pivots)


def betti(P):
    """Numbers of independent holes in each dimension over the field with two elements."""
    cells = cubes(P)
    ranks = [0]
    for r in range(1, len(cells)):
        index = {c: i for i, c in enumerate(cells[r-1])}
        rows = []
        for p, axes in cells[r]:
            row = 0
            for a in axes:
                rest = tuple(b for b in axes if b != a)
                row ^= 1 << index[p, rest]
                row ^= 1 << index[p[:a]+(p[a]+1,)+p[a+1:], rest]
            rows.append(row)
        ranks.append(rank(rows))
    ranks.append(0)
    return [len(cells[r])-ranks[r]-ranks[r+1] for r in range(len(cells))]


def holes(rule):
    """Holes of one face, from its own parts and Euler characteristic."""
    return parts(rule)-euler(set(rule))


def groups(n, holed):
    """Most disjoint groups of bars, each a pair with a hole or any three bars."""
    def best(free):
        if len(free) < 2:
            return 0
        first, rest = free[0], free[1:]
        out = best(rest)
        for other in rest:
            if (first, other) in holed:
                out = max(out, 1+best(tuple(k for k in rest if k != other)))
        for two in combinations(rest, 2):
            out = max(out, 1+best(tuple(k for k in rest if k not in two)))
        return out
    return best(tuple(range(n)))


def random_face(rng, rows, columns, chance):
    return {p for p in product(range(rows), range(columns)) if rng.random() < chance}


class Bars(unittest.TestCase):
    def attached(self, machine):
        """Closed cells reach the rim through sides, and no face has a hole."""
        for i, j, rule in B.all_pairs(machine):
            self.assertEqual(holes(rule), 0, (i, j))
            rows, columns = machine[0][i], machine[0][j]
            closed = set(product(range(rows), range(columns)))-set(rule)
            stack = [c for c in closed if c[0] in (0, rows-1) or c[1] in (0, columns-1)]
            closed -= set(stack)
            while stack:
                for q in steps(stack.pop()):
                    if q in closed:
                        closed.remove(q)
                        stack.append(q)
            self.assertFalse(closed, (i, j))

    def compare(self, machine):
        """The sliders stay out of sight: same places, same steps, same shape."""
        n = len(machine[0])
        old, hidden = B.legal(machine), B.attach_walls(machine)
        self.attached(hidden)
        new = B.legal(hidden)
        fibre = {}
        for p in new:
            fibre.setdefault(p[:n], set()).add(p[n:])
        self.assertEqual(set(fibre), old)
        for p in old:
            choices = [sorted({w[k] for w in fibre[p]}) for k in range(len(hidden[0])-n)]
            self.assertEqual(fibre[p], set(product(*choices)))
            for q in steps(p):
                if q in old:
                    self.assertTrue(fibre[p] & fibre[q])
        self.assertEqual((parts(old), euler(old)), (parts(new), euler(new)))
        return len(hidden[0])-n, len(old), len(new)

    def test_one_post(self):
        post = ((3, 3), {(0, 1): set(product(range(3), repeat=2))-{(1, 1)}})
        self.assertEqual(self.compare(post), (1, 8, 12))

    def test_street_map(self):
        self.assertEqual(holes(B.STREETS[1][0, 1]), 4)
        self.assertEqual(self.compare(B.STREETS), (1, 21, 30))

    def test_random_machines(self):
        rng = random.Random(1)
        used = []
        for _ in range(150):
            sizes = tuple(rng.randint(3, 5) for _ in range(rng.choice((2, 3))))
            rules = {(i, j): random_face(rng, sizes[i], sizes[j], .8)
                     for i, j in combinations(range(len(sizes)), 2)}
            used.append(self.compare((sizes, rules))[0])
        self.assertGreater(max(used), 2)

    def test_graphs_with_short_travel(self):
        rng = random.Random(2)
        for n in range(2, 7):
            edges = [e for e in combinations(range(n), 2) if rng.random() < .6]
            faces = H.graph_cube(n, edges, H.punch_card)
            rules = {pair: {(a, b) for a, line in enumerate(face)
                            for b, cell in enumerate(line) if cell == "o"}
                     for pair, face in zip(((0, 1), (0, 2), (1, 2)), faces)}
            machine = (tuple(map(len, (faces[0], faces[2], faces[1][0]))), rules)
            self.assertEqual((machine[0][0], euler(B.legal(machine))), (3, n-len(edges)))
            self.assertLessEqual(self.compare(machine)[0], n-1)

    def test_holes_need_groups_of_bars(self):
        rng = random.Random(3)
        seen = set()
        for turn in range(300):
            n = rng.choice((3, 4, 4, 4, 5))
            sizes = tuple(rng.randint(3, 4 if n < 5 else 3) for _ in range(n))
            chance = rng.choice((.85, .9, .95))
            rules = {(i, j): random_face(rng, sizes[i], sizes[j], rng.choice((chance, 1)))
                     for i, j in combinations(range(n), 2)}
            if turn % 3 == 0:                   # faces without holes
                for i, j in rules:
                    rules[i, j] |= B.loose_cells(sizes[i], sizes[j], rules[i, j])
            elif turn % 3 == 1 and n > 3:       # one post in each of two disjoint pairs
                k = rng.choice((1, 2, 3))
                for i, j in ((0, k), tuple(sorted({1, 2, 3}-{k}))):
                    rules[i, j] = set(product(range(sizes[i]), range(sizes[j])))-{(1, 1)}
            P = B.legal((sizes, rules))
            if not P:
                continue
            b = betti(P)
            count = {pair: holes(rule) for pair, rule in rules.items()}
            top = max(k for k in range(n+1) if b[k])
            self.assertLessEqual(top, groups(n, {pair for pair, h in count.items() if h}))
            if n == 4:
                self.assertLessEqual(b[2], sum(count[0, k]*count[tuple(sorted({1, 2, 3}-{k}))]
                                               for k in (1, 2, 3)))
            if not any(count.values()):
                self.assertLessEqual(top, n//3)
            seen.add((n, top))
        self.assertTrue({(3, 1), (4, 1), (4, 2), (5, 1)} <= seen, seen)

    def test_tori(self):
        post = ((3, 3), {(0, 1): set(product(range(3), repeat=2))-{(1, 1)}})
        self.assertEqual(betti(B.legal(B.side_by_side(post, post))), [1, 2, 1, 0, 0])
        rings = B.ring_bars(2)
        self.attached(rings)
        self.assertEqual(betti(B.legal(rings)), [1, 2, 1, 0, 0, 0, 0])

    def test_commuting_rings(self):
        for d in range(1, 4):
            pairs = list(combinations(range(d), 2))
            for bits in range(1 << len(pairs)):
                missing = [p for k, p in enumerate(pairs) if bits >> k & 1]
                machine = B.ring_bars(d, missing)
                self.assertEqual(len(machine[0]), 3*d)
                self.attached(machine)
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
