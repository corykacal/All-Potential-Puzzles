"""Checks of research/bars/three_plates.md.

Every machine is rebuilt from its three tables of open pairs. A fixed reading names the stations. The rest is cut into corridors and
the puzzle is read off from their doors. For the first two families every station is also collapsed to a single pose.
"""
from collections import Counter
from itertools import combinations
import math
import random
import unittest

if __package__:
    from . import three_plates as tp
else:
    import three_plates as tp


def steps(p):
    for i in range(3):
        yield p[:i]+(p[i]-1,)+p[i+1:]
        yield p[:i]+(p[i]+1,)+p[i+1:]


def parts(cells, step=steps):
    left, out = set(cells), []
    while left:
        todo = [left.pop()]
        piece = set(todo)
        while todo:
            for q in step(todo.pop()):
                if q in left:
                    left.remove(q)
                    piece.add(q)
                    todo.append(q)
        out.append(piece)
    return out


def collapses(cells):
    """Remove free faces from the complex of all filled cubes as long as possible. True if a single pose is left."""
    level = {(p, ()) for p in cells}
    cubes = set(level)
    while level:
        level = {(p, ax+(i,)) for p, ax in level for i in range(ax[-1]+1 if ax else 0, 3) if (p[:i]+(p[i]+1,)+p[i+1:], ax) in level}
        cubes |= level

    def faces(c):
        p, ax = c
        for i in ax:
            rest = tuple(j for j in ax if j != i)
            yield p, rest
            yield p[:i]+(p[i]+1,)+p[i+1:], rest

    def above(c):
        p, ax = c
        for i in {0, 1, 2}-set(ax):
            more = tuple(sorted(ax+(i,)))
            for q in (p, p[:i]+(p[i]-1,)+p[i+1:]):
                if (q, more) in cubes:
                    yield q, more
    todo = list(cubes)
    while todo:
        c = todo.pop()
        if c in cubes:
            up = list(above(c))
            if len(up) == 1 and not any(True for _ in above(up[0])):
                cubes -= {c, up[0]}
                todo += [f for f in [*faces(up[0]), *faces(c)] if f in cubes]
    return len(cubes) == 1


def plays(case, m, n, edges, strict):
    """Stations and corridors are connected, every corridor has two doors, no step joins two stations, and the doors are the moves."""
    legal = tp.poses(m)
    at = {p: m.sign(p) for p in legal}
    stations = [set() for _ in range(n)]
    for p, a in at.items():
        if a is not None:
            stations[a].add(p)
    for s in stations:
        case.assertEqual(len(parts(s)), 1)
        case.assertTrue(not strict or collapses(s))
    found = Counter()
    for c in parts(p for p in legal if at[p] is None):
        doors = [at[q] for p in c for q in steps(p) if at.get(q) is not None]
        case.assertEqual((len(c), len(doors)), (1, 2))
        found[tuple(sorted(doors))] += 1
    for p in legal:
        for q in steps(p):
            case.assertTrue(q not in legal or None in (at[p], at[q]) or at[p] == at[q])
    case.assertEqual(found, Counter(tuple(sorted(e)) for e in edges))
    return legal


def graphs(n, rng, some=4):
    al = list(combinations(range(n), 2))
    if n <= 4:
        return [[e for i, e in enumerate(al) if bits >> i & 1] for bits in range(1 << len(al))]
    return [[], al]+[[e for e in al if rng.random() < .5] for _ in range(some)]


def cells(m):
    return {(t, i, j) for t, table in enumerate(m.tables) for i, row in enumerate(table) for j in row}


class Machines(unittest.TestCase):
    def test_shared_rulers(self):
        for n in range(1, 8):
            for edges in graphs(n, random.Random(n), 30):
                m = tp.shared(n, edges)
                self.assertEqual(sum(m.size), 3*n+7+n % 2)
                plays(self, m, n, edges, True)

    def test_two_long_rulers(self):
        for n, A, M, N in [(1, 1, 1, 1), (2, 1, 1, 1), (3, 3, 1, 3), (3, 2, 1, 2), (4, 2, 1, 2), (4, 2, 2, 1), (5, 2, 1, 2), (6, 2, 1, 2),
                           (6, 3, 1, 3), (8, 3, 2, 2), (9, 3, 3, 1), (11, 4, 1, 5), (12, 4, 2, 3), (20, 5, 2, 4)]:
            for edges in graphs(n, random.Random(n)):
                m = tp.long_pair(n, edges, A, M, N)
                self.assertEqual(sum(m.size), tp.long_pair_total(n, A, M, N))
                plays(self, m, n, edges, True)

    def test_three_long_rulers(self):
        for n, A, M, N in [(1, 1, 1, 1), (2, 2, 1, 1), (2, 1, 1, 1), (3, 2, 1, 1), (4, 2, 1, 1), (6, 3, 1, 1), (7, 3, 1, 1), (10, 5, 1, 1),
                           (19, 5, 1, 1), (12, 4, 1, 2), (15, 5, 2, 1), (21, 11, 2, 2), (22, 11, 2, 2)]:
            for edges in graphs(n, random.Random(n), 2):
                m = tp.triple(n, edges, A, M, N)
                self.assertEqual(sum(m.size), tp.triple_total(n, A, M, N))
                plays(self, m, n, edges, False)

    def test_one_post_for_each_pair(self):
        """Taking out one contact adds exactly one move. Different moves have different contacts."""
        for make, n, more in [(tp.shared, 6, ()), (tp.long_pair, 6, (3, 1, 3)), (tp.triple, 6, (3, 1, 1)), (tp.triple, 9, (5, 1, 1))]:
            bare, seen = cells(make(n, [], *more)), set()
            for e in combinations(range(n), 2):
                new = cells(make(n, [e], *more))
                self.assertEqual((len(new-bare), len(bare-new)), (1, 0))
                seen |= new-bare
            self.assertEqual(len(seen), n*(n-1)//2)
            full = cells(make(n, list(combinations(range(n), 2)), *more))
            self.assertEqual(full-bare, seen)

    def test_totals(self):
        for N in range(1, 40):                                  # the parameters of the corollary
            A = 6*N-1
            self.assertGreaterEqual(18*N*N, A*(A+1)//2)
            for n in (A, 3*A, A*A*N):
                h = tp.wards(n, A)
                self.assertEqual(tp.triple_total(n, A, N, N), 9*N*h+24*h+5*A*A+22*A+15)
        for n in range(1, 3000):
            one, two, three = tp.best(n) if n % 500 == 0 else (3*n+7+n % 2, (9**9,), (9**9,))
            self.assertGreaterEqual(min(one, two[0], three[0]), 1.5*n-4.5)


class Bounds(unittest.TestCase):
    def test_neighbours_of_a_connected_set(self):
        """A connected set of m cells has at most 2m + 2 neighbours. Complete for m < 8, then random growth."""
        def around(s):
            return {(x+a, y+b) for x, y in s for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1))}-s
        level = {frozenset([(0, 0)])}
        for m in range(1, 8):
            self.assertTrue(all(len(around(s)) <= 2*m+2 for s in level))
            level = {s | {c} for s in level for c in around(s)} if m < 7 else ()
        rng = random.Random(1)
        for _ in range(50):
            s = {(0, 0)}
            for m in range(1, 60):
                self.assertLessEqual(len(around(s)), 2*m+2)
                s.add(rng.choice(sorted(around(s))))

    def test_posts_stand_beside_the_empty_puzzle(self):
        """The count behind the lower bound, on the machines themselves."""
        for make, n, more in [(tp.shared, 8, ()), (tp.long_pair, 8, (4, 2, 3)), (tp.triple, 8, (4, 1, 1))]:
            bare = make(n, [], *more)
            used = {c for x, y, z in tp.poses(bare) for c in ((0, x, y), (1, x, z), (2, y, z))}
            posts = cells(make(n, list(combinations(range(n), 2)), *more))-cells(bare)
            a, b, c = bare.size
            def side(p):
                return [(p[0], p[1]+1, p[2]), (p[0], p[1]-1, p[2]), (p[0], p[1], p[2]+1), (p[0], p[1], p[2]-1)]
            self.assertTrue(all(set(side(p)) & used for p in posts))
            pieces = Counter(next(iter(s))[0] for s in parts(used, side))
            self.assertLessEqual(max(pieces.values()), n)
            self.assertLessEqual(3*len(posts), 2*len(used)+2*len(posts)+2*sum(pieces.values()))
            self.assertLessEqual(len(used)+len(posts), a*b+a*c+b*c)

    def test_connected_sets_in_a_strip(self):
        """Growth of the number of sets in a strip of eight rows all of whose pieces reach the top or the bottom row."""
        def follow(column, mask, h):
            """Column labels: -1 closed, 0 reaches the border, others number the pieces that do not yet."""
            top = max(column+(0,))
            up = list(range(top+h+1))
            def root(x):
                while up[x] != x:
                    x = up[x]
                return x
            def tie(x, y):
                x, y = root(x), root(y)
                up[max(x, y)] = min(x, y)
            run = [-1]*h
            for i in range(h):
                if mask >> i & 1:
                    run[i] = run[i-1] if i and run[i-1] > 0 else top+1+i
                    if column[i] >= 0:
                        tie(column[i], run[i])
                    if i in (0, h-1):
                        tie(0, run[i])
            going = {column[i] for i in range(h) if run[i] > 0}
            if any(x not in going for x in column if x > 0):
                return None
            names = {0: 0}
            return tuple(-1 if r < 0 else names.setdefault(root(r), len(names)) for r in run)

        def build(h):
            index, order, out = {(-1,)*h: 0}, [(-1,)*h], []
            for s in order:
                row = []
                for mask in range(1 << h):
                    t = follow(s, mask, h)
                    if t is not None:
                        if t not in index:
                            index[t] = len(order)
                            order.append(t)
                        row.append(index[t])
                out.append(row)
            return order, out
        for h, width in ((2, 3), (3, 4), (4, 4)):                # against the definition
            order, out = build(h)
            count = Counter({0: 1})
            for _ in range(width):
                new = Counter()
                for s, k in count.items():
                    for t in out[s]:
                        new[t] += k
                count = new
            want = 0
            for bits in range(1 << (h*width)):
                s = {(i // width, i % width) for i in range(h*width) if bits >> i & 1}
                want += all(any(c[0] in (0, h-1) for c in piece) for piece in
                            parts(s, lambda c: [(c[0]+1, c[1]), (c[0]-1, c[1]), (c[0], c[1]+1), (c[0], c[1]-1)]))
            self.assertEqual(want, sum(k for s, k in count.items() if max(order[s]) <= 0))
        h = 8
        order, out = build(h)
        self.assertEqual(len(order), 835)
        weight = [1.0]*len(order)
        for _ in range(60):
            weight = [sum(weight[t] for t in row) for row in out]
            top = max(weight)
            weight = [x/top for x in weight]
        exact = [int(x*10**9)+1 for x in weight]
        rate = (1992425, 10000)                                 # one column multiplies the weight by less than 199.2425
        self.assertTrue(all(rate[1]*sum(exact[t] for t in row) <= rate[0]*x for row, x in zip(out, exact)))
        self.assertLess(math.log2(199.2425)/h, 0.95480)
        self.assertGreater(math.sqrt(1.5/0.95480), 1.2533)


if __name__ == '__main__':
    unittest.main()
