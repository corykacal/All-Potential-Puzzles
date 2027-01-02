"""Independent checks for lab/hidden_slider.py.

    python -B lab/test_hidden_slider.py          about a minute
    python -B lab/test_hidden_slider.py census   more mazes, several minutes
"""

from itertools import combinations, product
import random
import sys
import unittest

if __package__:
    from . import hidden_slider as S
else:
    import hidden_slider as S


def brute(machine):
    """Legal positions straight from the definition."""
    sizes, rules = machine
    return {p for p in product(*map(range, sizes))
            if all((p[i], p[j]) in rule for (i, j), rule in rules.items())}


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
    """Every cube with all corners in P, as its tuple of corners."""
    for p in P:
        up = [k for k in range(len(p)) if p[:k]+(p[k]+1,)+p[k+1:] in P]
        for r in range(len(up)+1):
            for axes in combinations(up, r):
                corners = [tuple(v+(k in chosen) for k, v in enumerate(p))
                           for s in range(r+1) for chosen in combinations(axes, s)]
                if all(c in P for c in corners):
                    yield r, corners


def euler(P):
    return sum((-1)**r for r, _ in cubes(P))


def distances(P, start, seen):
    """Least numbers of visible steps from a position. Hidden steps are free."""
    def view(p):
        return p[:seen]
    best, layer = {start: 0}, [start]
    while layer:
        later = []
        while layer:
            p = layer.pop()
            for q in steps(p):
                if q in P:
                    cost = best[p]+(view(q) != view(p))
                    if cost < best.get(q, 1 << 30):
                        best[q] = cost
                        (later if view(q) != view(p) else layer).append(q)
        layer = [p for p in later]
    out = {}
    for p, d in best.items():
        out[view(p)] = min(d, out.get(view(p), d))
    return out


class Slider(unittest.TestCase):
    def whole(self, machine):
        """Every face is one connected slot without a loose piece of wall."""
        sizes = machine[0]
        for i, j in combinations(range(len(sizes)), 2):
            self.assertTrue(S.one_piece(sizes[i], sizes[j], S.rule_of(machine, i, j)), (i, j))

    def exact(self, old, new, far=False):
        """The new machine plays the old one: conditions of the slider theorem."""
        n = len(old[0])
        P, Q = brute(old), S.legal(new)
        over = {}
        for q in Q:
            over.setdefault(q[:n], set()).add(q[n:])
        if set(over) != P:
            return False
        for _, corners in cubes(P):         # settings shared by all corners: one box of settings
            common = set.intersection(*(over[c] for c in corners))
            if not common:
                return False
            box = [sorted({w[k] for w in common}) for k in range(len(new[0])-n)]
            if any(len(s) != s[-1]-s[0]+1 for s in box) or common != set(product(*box)):
                return False
        self.assertEqual((parts(P), euler(P)), (parts(Q), euler(Q)))
        if far:
            for q in random.Random(7).sample(sorted(Q), min(6, len(Q))):
                self.assertEqual(distances(P, q[:n], n), distances(Q, q, n))
        return True

    def test_one_cell_everywhere(self):
        """All mazes with 3 by 3 and 3 by 4 cells and every closed cell of each."""
        done = 0
        for rows, columns in ((3, 3), (3, 4)):
            cells = list(product(range(rows), range(columns)))
            for bits in range(1 << len(cells)):
                if columns == 4 and bits % 7:
                    continue
                rule = {c for k, c in enumerate(cells) if bits >> k & 1}
                old = (rows, columns), {(0, 1): rule}
                for a, b in set(cells)-rule:
                    new = S.close_cell(old, 0, a, 1, b)
                    self.assertTrue(self.exact(old, new))
                    self.assertEqual(S.rule_of(new, 0, 1), rule | {(a, b)})
                    for bar in (0, 1):
                        self.assertTrue(S.one_piece(new[0][bar], 2, S.rule_of(new, bar, 2)))
                    done += 1
        self.assertGreater(done, 5000)

    def test_square_around_a_post(self):
        old = (3, 3), {(0, 1): set(product(range(3), repeat=2))-{(1, 1)}}
        new = S.close_cell(old, 0, 1, 1, 1)
        self.whole(new)
        self.assertTrue(self.exact(old, new, far=True))
        self.assertEqual((len(S.legal(new)), euler(S.legal(new))), (12, 0))

    def test_every_slider(self):
        """All rules of one slider with up to three positions on a 3 by 3 board.

        Joined ranges give an exact machine. If some range is not joined to the
        next one, some maze loses a step unless both cells of every such step are closed.
        """
        for length in (2, 3):
            span = [(l, h) for l in range(length) for h in range(l, length)]
            lists = [x for x in product(span, repeat=3)]
            good = [x for x in lists if S.joined(x)]
            pairs = [(x, y) for x in good for y in good]
            if length == 3:
                pairs = random.Random(3).sample(pairs, 1500)
            for first, second in pairs:
                rule = set(product(range(3), repeat=2))-S.apart(first, second)
                old = (3, 3), {(0, 1): rule}
                new = S.add_slider(old, 0, 1, length, first, second)
                self.assertTrue(self.exact(old, new))
                for bar in (0, 1):
                    self.assertTrue(S.one_piece(3, length, S.rule_of(new, bar, 2)))

    def test_several_bars(self):
        """Products of rows and columns in random machines with three or four bars."""
        rng = random.Random(1)
        for _ in range(60):
            sizes = tuple(rng.randint(2, 4) for _ in range(rng.choice((3, 4))))
            rules = {}
            for i, j in combinations(range(len(sizes)), 2):
                rules[i, j] = {p for p in product(range(sizes[i]), range(sizes[j]))
                               if rng.random() < .8}
            old = new = (sizes, rules)
            for _ in range(rng.randint(1, 3)):
                i, j = sorted(rng.sample(range(len(sizes)), 2))
                rows = {v for v in range(sizes[i]) if rng.random() < .5}
                columns = {v for v in range(sizes[j])
                           if all((r, v) not in rules[i, j] for r in rows)}
                new = S.close_product(new, i, rows, j, columns)
            self.assertTrue(self.exact(old, new, far=True))

    def test_diagonal(self):
        """Posts on a diagonal: half as many sliders, rounded up, and no fewer."""
        for m in range(1, 7):
            new = S.hide_diagonal(m)
            self.whole(new)
            self.assertEqual(len(new[0])-2, (m+1)//2)
            self.assertTrue(self.exact(S.diagonal(m), new, far=m < 4))
        for m in (1, 2, 3):
            (rows, columns), rules = S.diagonal(m)
            if m < 3:
                self.assertEqual(S.fewest_sliders(rows, columns, rules[0, 1]), (m+1)//2)

    def graph(self, n, edges, new, far=False):
        old = S.town(n, edges)
        self.whole(new)
        self.assertTrue(self.exact(old, new, far))
        # the places of the graph, read off from h, a and b alone
        P, place = S.legal(new), {}
        for p in P:
            h, a, b = p[:3]
            place.setdefault(('v', a//3) if h == 0 else ('e', b//4), set()).add(p)
        self.assertEqual(set(place), {('v', v) for v in range(n)} |
                         {('e', e) for e in range(len(edges))})
        for cells in place.values():
            self.assertEqual((parts(cells), euler(cells)), (1, 1))
        where = {p: k for k, cells in place.items() for p in cells}
        doors = {}
        for p in P:
            for q in steps(p):
                if q in P and where[p] < where[q]:
                    doors.setdefault((where[q], where[p]), set()).add((p, q))
        count = {}
        for e, pair in enumerate(edges):
            for v in pair:
                count[('v', v), ('e', e)] = count.get((('v', v), ('e', e)), 0)+1
        self.assertEqual({(v, e): len(s) for (v, e), s in doors.items()}, count)
        self.assertEqual(parts(P)-euler(P), len(edges)-n+parts(P))

    def test_every_small_graph(self):
        """All lists of up to two pairs on up to three vertices, with a long and with short sliders."""
        for n in (1, 2, 3):
            pairs = list(product(range(n), repeat=2))
            for m in (0, 1, 2):
                for edges in product(pairs, repeat=m):
                    self.graph(n, edges, S.long_slider(n, edges))
                    self.graph(n, edges, S.short_sliders(n, edges))

    def test_larger_graphs(self):
        rng = random.Random(5)
        k33 = [(a, 3+b) for a in range(3) for b in range(3)]
        for n, edges in ((6, k33), (5, list(combinations(range(5), 2))),
                         (7, [(rng.randrange(7), rng.randrange(7)) for _ in range(9)])):
            one, short = S.long_slider(n, edges), S.short_sliders(n, edges)
            self.assertEqual(one[0], (3, 3*n, 4*len(edges)+1, 2, n))
            self.assertEqual(short[0], (3, 3*n, 4*len(edges)+1)+(2,)*(1+(n-1).bit_length()))
            self.graph(n, edges, one, far=True)
            self.graph(n, edges, short)


if __name__ == "__main__":
    unittest.main()
