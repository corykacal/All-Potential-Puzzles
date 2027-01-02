"""Checks of research/bars/weave_board.md.

Settings are found again from the posts alone. Distances and the number of shortest plays come from breadth-first search.
The shape is compared through ranks over GF(2) of the cube complex on one side and of a simplicial complex on the other.
"""
from collections import Counter, deque
from itertools import combinations, permutations, product
import random
import unittest

if __package__:
    from . import weave_board as wb
else:
    import weave_board as wb

PETERSEN = 10, [(i, (i+1) % 5) for i in range(5)]+[(i, i+5) for i in range(5)]+[(5+i, 5+(i+2) % 5) for i in range(5)]


def graphs(n):
    """One labelled graph of each isomorphism type."""
    pairs, seen = list(combinations(range(n), 2)), set()
    moves = [[pairs.index(tuple(sorted((g[a], g[b])))) for a, b in pairs] for g in permutations(range(n))]
    for bits in range(1 << len(pairs)):
        if bits not in seen:
            seen.update(sum(1 << g[i] for i in range(len(pairs)) if bits >> i & 1) for g in moves)
            yield [pairs[i] for i in range(len(pairs)) if bits >> i & 1]


def cycle(n):
    return n, [(i, (i+1) % n) for i in range(n)]


def settings(n, edges, inner):
    """From the definition. A setting is a pair of sets of states."""
    fine = {(a, b) for a, b in edges} | {(b, a) for a, b in edges} | {(i, i) for i in range(n)}
    sides = [s for k in range(1, n+1) for s in combinations(range(n), k)]
    if inner:
        sides = [s for s in sides if all((a, b) in fine for a in s for b in s)]
    return {(frozenset(s), frozenset(t)) for s in sides for t in sides if all((a, b) in fine for a in s for b in t)}


def far(n, edges, start):
    """Distances and numbers of geodesics in the graph."""
    near = [{b for e in edges for a, b in (e, e[::-1]) if a == v} for v in range(n)]
    dist, ways, todo = {start: 0}, {start: 1}, deque([start])
    while todo:
        v = todo.popleft()
        for w in near[v]:
            if w not in dist:
                dist[w], ways[w] = dist[v]+1, 0
                todo.append(w)
            if dist[w] == dist[v]+1:
                ways[w] += ways[v]
    return dist, ways


def plays(board, start):
    dist, ways, todo = {start: 0}, {start: 1}, deque([start])
    states = frozenset().union(*(s | t for s, t in board))
    while todo:
        s, t = p = todo.popleft()
        for i in states:
            for q in ((s ^ {i}, t), (s, t ^ {i})):
                if q in board:
                    if q not in dist:
                        dist[q], ways[q] = dist[p]+1, 0
                        todo.append(q)
                    if dist[q] == dist[p]+1:
                        ways[q] += ways[p]
    return dist, ways


def rank(rows):
    lead, count = {}, 0
    for v in rows:
        while v:
            h = v.bit_length()
            if h not in lead:
                lead[h] = v
                count += 1
                break
            v ^= lead[h]
    return count


def reduced(levels, boundary):
    """Betti numbers over GF(2) without trailing zeros."""
    ranks = [0]
    for low, high in zip(levels, levels[1:]):
        place = {c: i for i, c in enumerate(low)}
        ranks.append(rank(sum(1 << place[f] for f in boundary(c)) for c in high))
    ranks.append(0)
    out = [len(level)-ranks[i]-ranks[i+1] for i, level in enumerate(levels)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def cubes(poses):
    """Betti numbers of the complex of all unit cubes with every corner legal. A pose is a tuple of integers."""
    levels = [[(p, ()) for p in poses]]
    while levels[-1]:
        here, up = set(levels[-1]), []
        for p, axes in levels[-1]:
            for i in range(axes[-1]+1 if axes else 0, len(p)):
                if (p[:i]+(p[i]+1,)+p[i+1:], axes) in here:
                    up.append((p, axes+(i,)))
        levels.append(up)

    def boundary(cell):
        p, axes = cell
        for k, i in enumerate(axes):
            rest = axes[:k]+axes[k+1:]
            yield p, rest
            yield p[:i]+(p[i]+1,)+p[i+1:], rest
    return reduced(levels[:-1], boundary)


def simplices(facets):
    cells = {c for f in facets for k in range(1, len(f)+1) for c in combinations(sorted(f), k)}
    levels = [[c for c in cells if len(c) == k] for k in range(1, max(map(len, cells))+1)]
    return reduced(levels, lambda c: [c[:k]+c[k+1:] for k in range(len(c))])


def vector(n, setting):
    return tuple(int(i in side) for side in setting for i in range(n))


def short_cycles(n, edges):
    """Triangles and squares as sets of edges."""
    name = {frozenset(e): i for i, e in enumerate(edges)}
    out = []
    for k in (3, 4):
        for loop in permutations(range(n), k):
            steps = [frozenset((loop[i], loop[(i+1) % k])) for i in range(k)]
            if loop[0] == min(loop) and loop[1] < loop[-1] and all(s in name for s in steps):
                out.append(sum(1 << name[s] for s in steps))
    return out


def girth(n, edges):
    best = None
    for e in edges:
        dist, _ = far(n, [f for f in edges if f != e], e[0])
        if e[1] in dist and (best is None or dist[e[1]]+1 < best):
            best = dist[e[1]]+1
    return best


def parts(cells, step):
    left, out = set(cells), []
    while left:
        todo = [left.pop()]
        piece = set(todo)
        while todo:
            for q in step(todo.pop()):
                if q in left:
                    left.discard(q)
                    piece.add(q)
                    todo.append(q)
        out.append(piece)
    return out


def flips(n):
    return lambda p: [(p[0] ^ {i}, p[1]) for i in range(n)]+[(p[0], p[1] ^ {i}) for i in range(n)]


class Board(unittest.TestCase):
    def test_settings(self):
        for n in range(1, 6):
            for edges in graphs(n):
                for inner in (False, True):
                    masks = {(frozenset(i for i in range(n) if s >> i & 1), frozenset(i for i in range(n) if t >> i & 1))
                             for s, t in wb.weave(n, edges, inner)}
                    self.assertEqual(masks, settings(n, edges, inner))

    def test_distances_and_counts(self):
        """Crossings only give 2d+2. Posts within each side give 4d."""
        for n in range(1, 6):
            for edges in graphs(n):
                boards = [settings(n, edges, inner) for inner in (False, True)]
                flat = not any(bin(c).count('1') == 3 for c in short_cycles(n, edges))
                for i in range(n):
                    d, geo = far(n, edges, i)
                    found = [plays(b, (frozenset([i]),)*2) for b in boards]
                    for j in range(n):
                        home = (frozenset([j]),)*2
                        if j not in d:
                            self.assertTrue(all(home not in dist for dist, _ in found))
                        elif j != i:
                            self.assertEqual(found[0][0][home], 2*d[j]+2)
                            self.assertEqual(found[0][1][home], 6 if d[j] == 1 else 2*geo[j])
                            self.assertEqual(found[1][0][home], 4*d[j])
                            if flat:
                                self.assertEqual(found[1][1][home], 6**d[j]*geo[j])

    def test_shape(self):
        """Closed neighbourhoods for crossings only, cliques with posts within each side. Equal to the graph exactly as stated."""
        for n in range(1, 6):
            for edges in graphs(n):
                near = [{v} | {b for e in edges for a, b in (e, e[::-1]) if a == v} for v in range(n)]
                whole = len(parts(range(n), lambda v: near[v]))
                graph = [whole, len(edges)-n+whole] if len(edges)-n+whole else [whole]
                plain = cubes([vector(n, p) for p in settings(n, edges, False)])
                self.assertEqual(plain, simplices(near))
                loops = plain[1] if len(plain) > 1 else 0
                self.assertEqual(loops, len(edges)-n+whole-rank(short_cycles(n, edges)))
                g = girth(n, edges)
                self.assertEqual(plain == graph, g is None or g >= 5)
                railed = cubes([vector(n, p) for p in settings(n, edges, True)])
                cliques = [s for k in range(1, n+1) for s in combinations(range(n), k)
                           if all(b in near[a] for a, b in combinations(s, 2))]
                self.assertEqual(railed, simplices(cliques))
                self.assertEqual(railed == graph, g != 3)

    def test_named_shapes(self):
        self.assertEqual(cubes([vector(4, p) for p in settings(*cycle(4), False)]), [1, 0, 1])      # a hollow ball
        self.assertEqual(cubes([vector(4, p) for p in settings(*cycle(4), True)]), [1, 1])
        self.assertEqual(cubes([vector(5, p) for p in settings(*cycle(5), False)]), [1, 1])
        self.assertEqual(cubes([vector(3, p) for p in settings(*cycle(3), True)]), [1])
        n, edges = PETERSEN
        board = {(frozenset(i for i in range(n) if s >> i & 1), frozenset(i for i in range(n) if t >> i & 1))
                 for s, t in wb.weave(n, edges)}
        self.assertEqual(cubes([vector(n, p) for p in board]), [1, 6])
        d, geo = far(n, edges, 0)
        dist, ways = plays(board, (frozenset([0]),)*2)
        for j in range(1, n):
            self.assertEqual((dist[(frozenset([j]),)*2], ways[(frozenset([j]),)*2]), (2*d[j]+2, 6 if d[j] == 1 else 2))

    def test_stars(self):
        """Without cycles shorter than five a setting has one bar on some side, or is the double pair of one move."""
        for n, edges in [cycle(5), cycle(6), cycle(7), (5, [(0, 1), (0, 2), (0, 3), (3, 4)])]:
            for s, t in settings(n, edges, False):
                self.assertTrue(len(s) == 1 or len(t) == 1 or s == t and len(s) == 2)

    def strict(self, n, edges, homes=None):
        """Board with posts within each side. Returns the corridors between the home settings as a list of pairs of states."""
        homes = range(n) if homes is None else homes
        board = settings(n, edges, True)
        rest = board-{(frozenset([v]),)*2 for v in homes}
        out = []
        for piece in parts(rest, flips(n)):
            ends = [v for v in homes for q in flips(n)((frozenset([v]),)*2) if q in piece]
            self.assertEqual(cubes([vector(n, p) for p in piece]), [1])
            out.append((tuple(sorted(ends)), len(piece)))
        return out

    def test_strict_realization(self):
        """With posts within each side a triangle-free graph is its board. A station is one setting and a corridor has seven."""
        for n in range(1, 6):
            for edges in graphs(n):
                if girth(n, edges) == 3:
                    continue
                # each corridor is entered by two different bars at either end
                want = Counter((tuple(sorted(e*2)), 7) for e in edges)
                self.assertEqual(Counter(self.strict(n, edges)), want)

    def test_subdivision(self):
        """Loops, parallel moves and short cycles become legal inputs after extra states are put on the moves."""
        rng = random.Random(4)
        cases = [(1, [(0, 0)]), (2, [(0, 1)]*3), (3, [(0, 1), (1, 2), (2, 0)]), (4, list(combinations(range(4), 2)))]
        cases += [(3, [(rng.randrange(3), rng.randrange(3)) for _ in range(4)]) for _ in range(3)]
        for n, edges in cases:
            inner = self.divide(n, edges, 4)
            self.assertEqual(Counter(ends for ends, _ in self.strict(*inner, homes=range(n))),
                             Counter(tuple(sorted(tuple(e)*2)) for e in edges))
            whole = len(parts(range(n), lambda v: {b for e in edges for a, b in (e, e[::-1]) if a == v}))
            size, more = self.divide(n, edges, 5)
            if size < 15:
                board = [tuple(m >> i & 1 for m in p for i in range(size)) for p in wb.weave(size, more)]
                self.assertEqual(cubes(board), [whole, len(edges)-n+whole])

    def divide(self, n, edges, shortest):
        """Put enough states on every move to remove cycles shorter than the given length."""
        size, out = n, []
        for a, b in edges:
            # a loop alone must become a cycle of full length. Two parallel moves share it
            extra = shortest-1 if a == b else (shortest+1)//2-1 if edges.count((a, b))+edges.count((b, a)) > 1 else 1
            path = [a]+list(range(size, size+extra))+[b]
            size += extra
            out += list(zip(path, path[1:]))
        g = girth(size, out)
        self.assertTrue(g is None or g >= shortest)
        return size, out


if __name__ == '__main__':
    unittest.main()
