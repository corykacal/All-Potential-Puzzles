"""Small cubes with one-piece faces. See research/universal/hole_free_small.md.

    python -B lab/test_hole_free_small.py           the regular checks
    python -B lab/test_hole_free_small.py census    also the 3 by 4 by 4 boxes

A face is hole-free when every wall cell reaches the rim through cells that
share a side or a corner. The census covers ALL triples of hole-free faces in
which each layer of constant x is joined to the next by some step. Every
connected part of position space lives in such a box. The sweep along x keeps,
for each choice of the yz face, the open lines at the current x, which pieces
are already joined, and whether a wall piece is still waiting to reach the rim.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import random
import sys
import unittest

if __package__:
    from . import hole_free as H
    from .test_hole_free import around, holes, legal, loose_walls, open_squares, parts, sides
else:
    import hole_free as H
    from test_hole_free import around, holes, legal, loose_walls, open_squares, parts, sides


def corners(p):
    return [(p[0]+a, p[1]+b) for a, b in product((-1, 0, 1), repeat=2) if a or b]


def hole_free(cells, rows, columns):
    wall = set(product(range(-1, rows+1), range(-1, columns+1)))-set(cells)
    return len(parts(wall, corners)) == 1


def loops(P):
    """Number of independent loops, summed over all parts of position space."""
    unit = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    chi = 0
    for p in P:
        for k in range(4):
            for axes in combinations(unit, k):
                cell = {tuple(a+sum(e[i] for e, s in zip(axes, t) if s)
                              for i, a in enumerate(p)) for t in product((0, 1), repeat=k)}
                chi += (-1)**k*(cell <= P)
    return len(parts(P, around))-chi


def cube_of(A, B, D):
    """Positions from the open y and z at each x and the open cells of yz."""
    return {(x, y, z) for x, (a, b) in enumerate(zip(A, B)) for y, z in D if y in a and z in b}


def core_graph(P):
    """Branch positions and routes after removing dead ends. P has no open square."""
    core = set(P)
    while True:
        tips = [p for p in core if sum(q in core for q in around(p)) < 2]
        if not tips:
            break
        core -= set(tips)
    near = {p: [q for q in around(p) if q in core] for p in core}
    branch = {p: k for k, p in enumerate(sorted(p for p in core if len(near[p]) > 2))}
    routes = Counter()
    for p in branch:
        for q in near[p]:
            last, here = p, q
            while here not in branch:
                last, here = here, next(r for r in near[here] if r != last)
            routes[tuple(sorted((branch[p], branch[here])))] += 1
    return len(branch), {pair: k//2 for pair, k in routes.items()}


# ---------------------------------------------------------------- the census

def touching(a, b):
    return any(abs(i-j) < 2 for i in a for j in b)


def wall_rule(width):
    """Follow the walls of a face line by line. Lines are bit sets of open cells.

    With at most four cells in a line its inner walls form one piece, so one
    bit says whether that piece still waits for the rim. None means it is loose.
    """
    @lru_cache(None)
    def step(line, waiting, following, last):
        old = [i for i in range(width) if not line >> i & 1]
        new = [i for i in range(width) if not following >> i & 1]
        inner_old, inner_new = ([i for i in w if 0 < i < width-1] for w in (old, new))
        rim_old, rim_new = ([i for i in w if i in (0, width-1)] for w in (old, new))
        if last:
            return None if waiting and not touching(inner_old, new) else 0
        held = (touching(inner_new, rim_new) or touching(inner_new, rim_old)
                or not waiting and touching(inner_new, inner_old))
        if waiting and not touching(inner_old, rim_new):
            if not touching(inner_old, inner_new):
                return None
        elif waiting and touching(inner_old, inner_new):
            held = True
        return int(bool(inner_new) and not held)
    return step


def yz_faces(b, c, corridors):
    cells = list(product(range(b), range(c)))
    for bits in range(1, 1 << b*c):
        D = frozenset(p for k, p in enumerate(cells) if bits >> k & 1)
        if corridors and any({(y+1, z), (y, z+1), (y+1, z+1)} <= D for y, z in D):
            continue
        images = []
        for fy, fz in product((0, 1), repeat=2):
            E = [(b-1-y if fy else y, c-1-z if fz else z) for y, z in D]
            images += [sorted(E)]+([sorted((z, y) for y, z in E)] if b == c else [])
        if sorted(D) == min(images) and hole_free(D, b, c):
            yield D


def most_loops(b, c, travel, corridors=False):
    """Largest number of loops for x = 2, ..., travel. It bounds every single part."""
    rule_y, rule_z = wall_rule(b), wall_rule(c)
    best = [0]*(travel+1)
    for D in yz_faces(b, c, corridors):
        @lru_cache(None)
        def pieces(A, B):
            return sorted(parts([(y, z) for y, z in D if A >> y & 1 and B >> z & 1], sides),
                          key=min)

        @lru_cache(None)
        def links(s, t):
            return [[next(k for k, u in enumerate(pieces(*w)) if p in u) for w in (s, t)]
                    for p in (min(u) for u in pieces(s[0] & t[0], s[1] & t[1]))]

        lines = [s for s in product(range(1, 1 << b), range(1, 1 << c)) if pieces(*s)]
        follow = {s: [t for t in lines if links(s, t) and not (corridors and any(
            m & m >> 1 for m in (s[0] & t[0], s[1] & t[1])))] for s in lines}
        states = {(s, 0, 0, tuple(range(len(pieces(*s))))): 0 for s in lines}
        for x in range(2, travel+1):
            after = {}
            for (s, u, v, joined), count in states.items():
                for t in follow[s]:
                    done = (rule_y(s[0], u, t[0], True) is not None
                            and rule_z(s[1], v, t[1], True) is not None)
                    u2, v2 = rule_y(s[0], u, t[0], False), rule_z(s[1], v, t[1], False)
                    go = x < travel and u2 is not None and v2 is not None
                    if not done and not go:
                        continue
                    base, total = max(joined)+1, count
                    parent = list(range(base+len(pieces(*t))))

                    def root(k):
                        while parent[k] != k:
                            k = parent[k]
                        return k
                    for i, j in links(s, t):
                        i, j = root(joined[i]), root(base+j)
                        total += i == j
                        parent[i] = j
                    if done:
                        best[x] = max(best[x], total)
                    if go:
                        names = {}
                        key = (t, u2, v2, tuple(names.setdefault(root(k), len(names))
                                                for k in range(base, len(parent))))
                        after[key] = max(after.get(key, 0), total)
            states = after
    return best[2:]


# ------------------------------------------------------------------ the checks

def two_level_bound(b, c):
    return ((b-1)//2)*((c-1)//2)


class TwoPositions(unittest.TestCase):
    def test_smallest_loop_is_unique(self):
        side = range(3)
        subsets = [frozenset(s) for k in range(4) for s in combinations(side, k)]
        faces = [D for bits in range(1, 512)
                 if hole_free(D := frozenset(divmod(k, 3) for k in range(9) if bits >> k & 1),
                              3, 3)]
        self.assertEqual(len(faces), 510)
        found = []
        ring = set(product(side, repeat=2))-{(1, 1)}
        for A, B in product(product(subsets, repeat=2), repeat=2):
            seen = {(y, z) for a, b in zip(A, B) for y in a for z in b}
            if not ring <= seen:
                continue            # a hole is surrounded by eight open cells
            for D in faces:
                if ring <= D and loops(cube_of(A, B, D)):
                    found.append((A, B, D))
        whole, comb = frozenset(side), frozenset((0, 2))
        self.assertEqual(Counter(found), Counter([((whole, comb), (comb, whole), faces[-1]),
                                                  ((comb, whole), (whole, comb), faces[-1])]))

    def test_bound(self):
        rng = random.Random(1)
        seen = Counter()
        for _ in range(900):
            b, c = rng.randint(2, 7), rng.randint(2, 7)
            D = {p for p in product(range(b), range(c)) if rng.random() < .97}
            wall = set(product(range(-1, b+1), range(-1, c+1)))-D
            D |= wall-next(part for part in parts(wall, corners) if (-1, -1) in part)
            A, B = ([{i for i, t in enumerate(lines) if x in t} for x in (0, 1)]
                    for lines in ([rng.choice(((0,), (1,), (0, 1), (0, 1))) for _ in range(w)]
                                  for w in (b, c)))
            found = loops(cube_of(A, B, D))
            self.assertLessEqual(found, two_level_bound(b, c))
            seen[found] += 1
        self.assertGreater(seen[1], 40)
        self.assertGreater(seen[2], 5)
        for b, c in product(range(1, 9), repeat=2):
            cube = H.two_combs((b+1)//2, (c+1)//2)
            self.assertEqual(loops(legal(cube)), two_level_bound(b, c))

    def test_full_count_leaves_layers_of_two(self):
        """With as many loops as a 2 by 3 by c box allows, each hole lies in a
        layer of constant z that holds just two positions."""
        for c, full in ((3, 2), (5, 2), (7, 2)):
            D, count = set(product(range(3), range(c))), 0
            for a, b in product(range(1, 8), repeat=2):
                A = [{y for y in range(3) if m >> y & 1} for m in (a, b)]
                # the holes are (1, z) for odd z and all cells around them are open
                choices = [[t for t in product((0, 1), repeat=2)
                            if (a*t[0] | b*t[1]) == (5 if z % 2 else 7)]
                           for z in range(c)]
                for lines in product(*choices):
                    B = [{z for z in range(c) if lines[z][x]} for x in (0, 1)]
                    P = cube_of(A, B, D)
                    if loops(P) == (c-1)//2:
                        count += 1
                        layer = Counter(z for _, _, z in P)
                        self.assertEqual({layer[z] for z in range(1, c, 2)}, {2})
            self.assertEqual(count, full)


class Census(unittest.TestCase):
    def test_short_boxes(self):
        self.assertEqual(most_loops(2, 2, 7), [0]*6)
        self.assertEqual(most_loops(2, 3, 7), [0, 1, 1, 2, 2, 3])
        self.assertEqual(most_loops(3, 3, 6), [1, 1, 1, 2, 2])

    def test_corridors_only(self):
        self.assertEqual(most_loops(3, 3, 9, corridors=True), [0]*8)

    def test_random_members_obey_the_census(self):
        rng = random.Random(2)
        for _ in range(1000):
            X, b, c, cap = rng.choice(((3, 3, 4, 1), (3, 3, 5, 2), (3, 4, 4, 2)))
            cube = []
            for rows, columns in ((X, b), (X, c), (b, c)):
                face = {p for p in product(range(rows), range(columns)) if rng.random() < .85}
                wall = set(product(range(-1, rows+1), range(-1, columns+1)))-face
                cube.append(face | wall-next(w for w in parts(wall, corners) if (-1, -1) in w))
            P = {(x, y, z) for x, y in cube[0] for z in range(c)
                 if (x, z) in cube[1] and (y, z) in cube[2]}
            self.assertLessEqual(loops(P), cap)


class Drawings(unittest.TestCase):
    def one_piece(self, cube):
        for face in cube:
            self.assertEqual((loose_walls(face), holes(face)), ([], (1, 0)))

    def test_theta(self):
        flat = H.two_combs(2, 3)
        thick = (("oooo", "#ooo", "oooo"), ("oooo", "#ooo", "oooo"),
                 ("#ooo", "oo#o", "o###", "oo##"))
        for cube, box, count in ((flat, (2, 3, 5), 19), (thick, (3, 4, 4), 21)):
            self.one_piece(cube)
            self.assertEqual((len(cube[0]), len(cube[2]), len(cube[2][0])), box)
            P = legal(cube)
            self.assertEqual((len(P), open_squares(P)), (count, 0))
            self.assertEqual(core_graph(P), (2, {(0, 1): 3}))

    def test_k4_and_k33(self):
        cube = H.complete(4)
        self.one_piece(cube)
        self.assertEqual(core_graph(legal(cube)), (4, {e: 1 for e in combinations(range(4), 2)}))
        cube = H.two_combs(3, 3)
        self.one_piece(cube)
        branches, routes = core_graph(legal(cube))
        self.assertEqual((branches, len(routes), set(routes.values())), (6, 9, {1}))
        friends = {v: frozenset(w for e in routes for w in e if v in e and w != v)
                   for v in range(6)}
        self.assertEqual(sorted(map(len, set(friends.values()))), [3, 3])

    def corridors(self, cube, cells):
        self.one_piece(cube)
        for face, count in zip(cube, cells):
            open_cells = {(r, c) for r, line in enumerate(face)
                          for c, s in enumerate(line) if s == "o"}
            self.assertEqual(len(open_cells), count)
            self.assertFalse(any({(r+1, c), (r, c+1), (r+1, c+1)} <= open_cells
                                 for r, c in open_cells))
        return sorted(parts(legal(cube), around), key=len)

    def test_rickard_loop(self):
        face = ("o#ooo", "o###o", "ooooo", "o###o", "ooo#o")
        turned = tuple("".join(face[z][x] for z in range(5)) for x in range(5))
        *single, loop = self.corridors((face, turned, face), (17, 17, 17))
        self.assertEqual([len(s) for s in single], [1, 1, 1])
        self.assertEqual(len(loop), 48)
        self.assertTrue(all(sum(q in loop for q in around(p)) == 2 for p in loop))

    def test_two_loops_from_three_corridor_mazes(self):
        cube = (("####o#ooo", "####o###o", "o#ooooooo", "o###o###o",
                 "ooooooo#o", "o###o####", "ooo#o####"),
                ("####ooooo", "######o#o", "ooooo#o#o", "##o#o#o##",
                 "o#o#ooooo", "o#o######", "ooooo####"),
                ("o#ooo####", "o###o####", "ooooo####", "o###o####",
                 "ooo#o#ooo", "####o###o", "####ooooo", "####o###o",
                 "####ooo#o"))
        *single, large = self.corridors(cube, (31, 31, 33))
        self.assertEqual(([len(s) for s in single], len(large)), ([1]*6, 93))
        self.assertEqual(core_graph(large)[0], 2)
        self.assertEqual(loops(large), 2)

    def test_k4_from_three_corridor_mazes(self):
        cube = (("######o#ooo", "######o###o", "##o#ooooooo", "##o###o###o",
                 "o#ooooooo#o", "o#o###o#o##", "o#ooo#o#o##", "o#######o##",
                 "ooooooooo##", "o#######o##", "o#######o##", "o#######o##",
                 "ooooo###o##"),
                ("####ooooo####", "######o#o####", "ooooo#o#o####", "##o#o#o######",
                 "o#o#ooooooooo", "o#o#####o###o", "ooooo###o###o", "########o###o",
                 "####o###o###o", "####o###o####", "####o###o####", "####o###o####",
                 "####ooooooooo"),
                ("####o###ooooo", "####o#######o", "o#ooo#######o", "o###o#######o",
                 "ooooooooooooo", "o###o#######o", "ooo#o#ooo###o", "####o###o###o",
                 "####ooooo###o", "####o###o####", "####ooo#o####"))
        *single, large = self.corridors(cube, (59, 59, 55))
        self.assertEqual(([len(s) for s in single], len(large)), ([1]*14, 192))
        self.assertEqual(core_graph(large),
                         (4, {e: 1 for e in combinations(range(4), 2)}))


@unittest.skipUnless(sys.argv[1:] == ["census"], "run with the word census")
class LongCensus(unittest.TestCase):
    def test_three_by_four_by_four(self):
        self.assertEqual(most_loops(3, 4, 4), [1, 1, 2])

    def test_corridors_only(self):
        self.assertEqual(most_loops(3, 4, 8, corridors=True), [0]*7)


if __name__ == "__main__":
    unittest.main(argv=sys.argv[:1])
