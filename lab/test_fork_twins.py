"""Independent checks of the fork and its augmented component invariants."""
from fractions import Fraction
from itertools import product
import unittest

if __package__:
    from .fork_twins import TOP, BOTTOM, EASY, HARD, fixed_labels, generate, rules
    from .filtration import compile_board, parse
else:
    from fork_twins import TOP, BOTTOM, EASY, HARD, fixed_labels, generate, rules
    from filtration import compile_board, parse


def inverse(columns):
    """Exact elimination, used only on the 6 by 6 and 12 by 12 blocks."""
    n = len(columns)
    rows = [list(map(Fraction, col))+[int(i == j) for j in range(n)]
            for i, col in enumerate(columns)]
    for i in range(n):
        k = next(k for k in range(i, n) if rows[k][i])
        rows[k], rows[i] = rows[i], rows[k]
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for k, row in enumerate(rows):
            if k != i:
                rows[k] = [v-row[i]*w for v, w in zip(row, rows[i])]
    return [row[n:] for row in rows]


def incidence(p):
    """Map the regular orbit and p fixed labels to p+1 quotient orbits."""
    cols = []
    for y, x in product(range(p), repeat=2):
        values = [x, y] + [x + m*y for m in range(1, p)]
        cols.append([(v % p == i) - (j == 1)
                     for j, v in enumerate(values) for i in range(p)])
    for fixed in range(1, p+1):
        cols.append([Fraction(int(i//p == fixed), p) for i in range(p*p+p)])
    return cols


def renamed(data, grades):
    names = {g: s for s, g in grades.items()}
    return {(names[g], names[k]): m for (g, k), m in parse(data)[1].items()}


def collisions(arrows, h):
    """Any newly comparable corner must select equal outcomes at every copy."""
    a, b = TOP[h]
    left = list(zip(*(arrows[a+h, h+str(j)] for j in range(3))))
    right = list(zip(*(arrows[b+h, h+str(j)] for j in range(3))))
    return [(i, j) for i, x in enumerate(left) for j, y in enumerate(right) if x == y]


def components(board, grade):
    """Recover component images from the actual control graph at one grade."""
    nodes = board['controls']
    active = {i for i, v in enumerate(nodes)
              if all(p <= b+1 for p, b in zip(v['prices'], grade))}
    adj = {i: [] for i in active}
    for i, j in board['allowed_pairs']:
        if i in active and j in active:
            adj[i].append(j)
            adj[j].append(i)
    images = {}
    while active:
        stack = [active.pop()]
        seen = set(stack)
        while stack:
            for j in adj[stack.pop()]:
                if j in active:
                    seen.add(j)
                    stack.append(j)
                    active.remove(j)
        label, = (nodes[i]['face'][0] for i in seen if nodes[i]['grade'] == grade)
        for i in seen:
            images[nodes[i]['grade'], nodes[i]['face'][0]] = label
    return images


class ForkTwinsTest(unittest.TestCase):
    def test_eight_variants(self):
        for bits in product([False, True], repeat=3):
            easy = ''.join(h for h, yes in zip(TOP, bits) if yes)
            grades, data = generate(rules(easy))
            self.assertEqual(len(grades), 18)
            self.assertEqual({len(g) for g in grades.values()}, {2 if easy else 3})
            self.assertEqual(len(data['arrows']), 57 if easy else 42)
            arrows = renamed(data, grades)
            for h, (a, b) in TOP.items():
                self.assertEqual(collisions(arrows, h), [(6, 6), (7, 7)] if h in easy else [])
                for j in range(3):
                    t = h+str(j)
                    self.assertTrue(set(arrows[a, t]).isdisjoint(arrows[b, t]))
                    for i in (a, b):
                        self.assertFalse(set(arrows[i, t]) <= set(arrows[(b if i == a else a)+h, t]))
            for x in BOTTOM:
                h, k = [h for h in TOP if x in TOP[h]]
                self.assertEqual(arrows[x, x+h], (0, 1, 0))
                self.assertEqual(arrows[x, x+k], (0, 0, 1))
            board = compile_board(data)
            self.assertEqual(len(board['controls']), 147)
            for t, g in grades.items():
                expected = {(grades[s], i): v for (s, u), m in arrows.items()
                            if u == t for i, v in enumerate(m)}
                self.assertEqual(components(board, g), expected)

    def check_naturality(self, columns, large):
        """Check all 42 prescribed maps, including collisions of private branches."""
        games = []
        for mask in ('DTE', ''):
            grades, data = generate(rules(mask, large))
            arrows = renamed(data, grades)
            for h in TOP:
                self.assertEqual(len(collisions(arrows, h)), (6 if large else 2) if mask else 0)
            games.append(arrows)
        easy, hard = games
        n = len(columns)
        for (s, t), hard_map in hard.items():
            easy_map = easy[s, t]
            if s == t:
                self.assertEqual(easy_map, hard_map)
                continue
            private = 3 if s in BOTTOM else 2
            self.assertEqual(easy_map[:private], hard_map[:private])
            if s in BOTTOM:
                self.assertLess(max(easy_map), len(easy[t, t])-n)
                continue
            self.assertLess(max(easy_map[:private]), 4)
            self.assertEqual(set(hard_map[private:]), set(range(4, 4+n)))
            for i, col in enumerate(columns):
                via_hard = {hard_map[private+j]-4: v for j, v in col.items()}
                self.assertEqual(via_hard, columns[easy_map[private+i]-4])

    def test_six_labels(self):
        # Four times the map in the note, with sums equal to four.
        cols = [[2+a, 2-a, b, -b, a*b, -a*b] for b, a in product((1, -1), repeat=2)]
        cols += [[0, 0, 2, 2, 0, 0], [0, 0, 0, 0, 2, 2]]
        self.assertEqual({sum(col) for col in cols}, {4})
        self.assertTrue(all(x.denominator in (1, 2, 4, 8, 16)
                            for col in inverse(cols) for x in col))
        self.check_naturality([{j: v for j, v in enumerate(col) if v} for col in cols], False)

    def test_characteristic_two(self):
        # The columns of (sigma-I)(tau-I) have one nonzero value or none.
        for (_, sigma, tau), expected in [(EASY, {0, 15}), (HARD, {0})]:
            columns = {(1 << i) ^ (1 << sigma[i]) ^ (1 << tau[i]) ^ (1 << sigma[tau[i]])
                       for i in range(6)}
            self.assertEqual(columns, expected)

    def test_integer_equivalence(self):
        a, b = incidence(3), incidence(2)
        ai, bi = inverse(a), inverse(b)
        c = -9

        def block(first, second):
            # Each input label has coordinates (i,j) on a 6 by 12 product.
            cols = []
            for i, j in product(range(6), range(12)):
                col = {}
                for index, (scale, matrix) in enumerate([first, second]):
                    on_two = len(matrix) == 6
                    for k, v in enumerate(matrix[i if on_two else j]):
                        coef = scale*v
                        self.assertEqual(coef.denominator, 1)
                        if coef:
                            target = k*12+j if on_two else i*12+k
                            col[72*index+target] = int(coef)
                self.assertEqual(sum(col.values()), 1)
                cols.append(col)
            return cols

        # Hard labels list (+,-) before (-,+), so the two output blocks
        # appear in reverse order compared with the displayed matrix.
        forward = block((c, a), (1-c, b)) + block((1+c, bi), (-c, ai))
        backward = block((c, ai), (1-c, b)) + block((1+c, bi), (-c, a))
        for left, right in [(forward, backward), (backward, forward)]:
            for i, col in enumerate(left):
                out = [0]*144
                for j, v in col.items():
                    for k, w in right[j].items():
                        out[k] += v*w
                self.assertEqual(out, [int(i == k) for k in range(144)])
        self.check_naturality(forward, True)

    def test_other_tables(self):
        mixed = dict(D=HARD, T=((0, 1), (1, 0)), E=EASY*2)
        self.assertEqual(fixed_labels(mixed), {'D': [], 'T': [], 'E': [4, 5]})
        grades, data = generate(mixed)
        self.assertEqual(len(grades['l']), 2)
        parse(data)
        for bad in ((), ((1, 0),), ((0, 1), (1, 1))):
            with self.assertRaises(ValueError):
                generate(dict(mixed, D=bad))


if __name__ == '__main__':
    unittest.main()
