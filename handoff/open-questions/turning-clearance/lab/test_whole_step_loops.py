"""Independent checks of the complex of whole steps against convex pieces and real placements."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
import unittest

if __package__:
    from . import whole_step_loops as w
else:
    import whole_step_loops as w


def grow(random, size, dim):
    """A random connected solid of unit cubes."""
    part = {(0,)*dim}
    while len(part) < size:
        c = random.choice(sorted(part))
        x = random.randrange(dim)
        part.add(tuple(v+(i == x)*random.choice((-1, 1)) for i, v in enumerate(c)))
    return tuple(sorted(part))


def puzzles(seed, number, blocks):
    random = Random(seed)
    while number:
        dim = random.choice((2, 2, 3))
        box = tuple(random.randint(1, 4 if dim == 2 else 2) for _ in range(dim))
        n = random.randint(1, 3)
        if blocks:
            parts = tuple(w.block(*(random.randint(1, 2) for _ in range(dim))) for _ in range(n))
        else:
            parts = tuple(grow(random, random.randint(1, 5), dim) for _ in range(n))
        room = list(product(*map(range, box)))
        fixed = tuple(random.sample(room, random.randint(0, len(room)//4)))
        puzzle = w.Puzzle(box, parts, fixed)
        if 0 < len(w.legal_places(puzzle)) < 500:
            number -= 1
            yield random, puzzle


def legal(puzzle, place):
    """Directly from the definition, for real places given as fractions."""
    dim, n = len(puzzle.box), len(puzzle.parts)
    at = [place[dim*i:dim*i+dim] for i in range(n)]
    if any(c[x]+a[x] < 0 or c[x]+a[x]+1 > puzzle.box[x]
           for part, a in zip(puzzle.parts, at, strict=True) for c in part for x in range(dim)):
        return False
    solids = [[w.add(c, a) for c in part] for part, a in zip(puzzle.parts, at, strict=True)]
    solids.append(list(puzzle.fixed))
    return all(any(abs(a-b) >= 1 for a, b in zip(c, d, strict=True))
               for one, two in combinations(solids, 2) for c in one for d in two)


def corners(puzzle, place):
    """Round all places on an axis up from a common height on, for every height and axis."""
    dim = len(puzzle.box)
    lists = []
    for x in range(dim):
        parts = {v % 1 for v in place[x::dim]}-{0}
        lists.append([[v//1+(v % 1 >= h) for v in place[x::dim]] for h in (*parts, 1)])
    for choice in product(*lists):
        yield tuple(int(v) for axis in zip(*choice, strict=True) for v in axis)


class WholeStepLoops(unittest.TestCase):
    def test_known_trays(self):
        S = w.S
        # Alpert and others: three squares in a 2 by 2 tray are two circles. Gonzalez, Kahle and
        # Wawrykow: in a 3 by 3 tray the loops are those of three points in the plane.
        self.assertEqual(w.whole_steps(w.Puzzle((2, 2), (S,)*3)), (2, 2))
        self.assertEqual(w.whole_steps(w.Puzzle((3, 3), (S,)*3)), (1, 3))
        self.assertEqual(w.whole_steps(w.Puzzle((3, 3), (S,)*3), 3), (1, 3))

    def test_convex_pieces(self):
        """Any solids: whole steps, real space and real space with a small gap."""
        seen, done = set(), 0
        for random, puzzle in puzzles(1, 120, False):
            whole = w.whole_steps(puzzle)
            n = len(puzzle.parts)
            N = random.randint(2*n+3, 200)
            gap = random.randint(1, (N-1)//(n+1))
            try:
                self.assertEqual(whole, w.convex(puzzle), puzzle)
                self.assertEqual(whole, w.convex(puzzle, gap, N), (puzzle, gap, N))
            except ValueError:
                continue
            seen.add(whole)
            done += 1
        self.assertGreater(len(seen), 8)
        self.assertGreater(done, 100)

    def test_blocks(self):
        """Rectangular blocks: steps of single blocks are enough, modulo 2 and modulo 3."""
        seen = set()
        for _, puzzle in puzzles(2, 120, True):
            whole = w.whole_steps(puzzle)
            self.assertEqual(whole, w.single_steps(puzzle), puzzle)
            self.assertEqual(w.whole_steps(puzzle, 3), w.single_steps(puzzle, 3), puzzle)
            seen.add(whole)
        self.assertGreater(len(seen), 8)

    def test_locked_rings(self):
        """Any solids: without a locked ring of moving parts single steps are enough."""
        free = locked = spare = 0
        shapes = [w.solid(s) for s in ('#', '##', '###', '#.#/###', '##/#.', '.#/##/.#', '#..#/####',
                                       '##/#./##', '#./##', '###/#.#/###', '###/#.#/#.#')]
        pairs = [w.Puzzle((a, b), two) for two in combinations(shapes, 2)
                 for a, b in ((3, 4), (4, 4), (3, 5))]
        cases = [puzzle for _, puzzle in puzzles(5, 100, False)]
        cases += [puzzle for puzzle in pairs if w.legal_places(puzzle)]
        for puzzle in cases:
            if len(puzzle.parts) == 1:
                continue
            try:
                ring = w.locked(puzzle)
            except ValueError:
                continue
            same = w.whole_steps(puzzle) == w.single_steps(puzzle)
            self.assertTrue(ring or same, puzzle)
            free += not ring
            locked += ring and not same
            spare += ring and same
        self.assertGreater(free, 100)
        self.assertGreater(min(locked, spare), 3)
        self.assertTrue(w.locked(w.EXAMPLES['peg in a ring, 5 by 5 tray']))

    def test_corners(self):
        """A real placement is legal exactly when all corners of its cell are."""
        yes = no = 0
        for random, puzzle in puzzles(3, 150, False):
            places = w.legal_places(puzzle)
            for _ in range(120):
                base = random.choice(places)
                q = random.choice((1, 2, 3, 5))
                # Push groups by common amounts, so that touching parts are common.
                push = [F(random.randint(-q, q), q) for _ in range(2)]
                place = tuple(v+random.choice((0, 0, *push)) for v in base)
                real = legal(puzzle, place)
                self.assertEqual(real, all(legal(puzzle, c) for c in corners(puzzle, place)))
                yes += real and any(v % 1 for v in place)
                no += not real
        self.assertGreater(min(yes, no), 1000)

    def test_bound_is_sharp(self):
        tray = w.Puzzle((2, 2), (w.S,)*3)
        self.assertEqual(w.convex(tray, 249, 1000), (2, 2))
        self.assertEqual(w.convex(tray, 1, 4)[0], 1)

    def test_printed_parts(self):
        """Parts trimmed evenly on the outside touch exactly like parts with every cell trimmed."""
        random = Random(4)

        def cubes(part, N, t, even):
            fine = {tuple(N*v+a for v, a in zip(c, d, strict=True))
                    for c in part for d in product(range(N), repeat=len(c))}
            if even:
                near = list(product((-t, t), repeat=len(part[0])))
                return {c for c in fine if all(w.add(c, d) in fine for d in near)}
            return {c for c in fine if all(t <= v % N < N-t for v in c)}
        for _ in range(60):
            one, two = (grow(random, random.randint(1, 5), 2) for _ in range(2))
            N = random.randint(5, 8)
            s = random.randint(0, (N-1)//2)
            t = random.randint(0, (N-1)//2-s)
            apart = [{w.add(c, (-d[0], -d[1])) for c in cubes(one, N, s, even)
                      for d in cubes(two, N, t, even)} for even in (False, True)]
            self.assertEqual(*apart)

    def test_groove(self):
        """A solid between trimmed cells and full cells can gain a loop or a piece."""
        N, trim, floor, block = w.groove_solids()
        self.assertLess(2*2*trim, N)                     # the bound of printed_iff_whole
        self.assertTrue(set(product(range(trim, N-trim), repeat=3)) <= block)
        self.assertTrue(all(0 <= v < N for c in block for v in c))
        for i, j in product(range(3), repeat=2):
            inner = product(range(N*i+trim, N*i+N-trim), range(N*j+trim, N*j+N-trim),
                            range(trim-N, -trim))
            self.assertTrue(set(inner) <= floor)
        for part in (floor, block):                      # each solid is one piece
            todo, seen = [next(iter(part))], set()
            while todo:
                c = todo.pop()
                if c in part and c not in seen:
                    seen.add(c)
                    todo += [w.add(c, d) for d in ((1, 0, 0), (0, 1, 0), (0, 0, 1),
                                                   (-1, 0, 0), (0, -1, 0), (0, 0, -1))]
            self.assertEqual(seen, part)
        self.assertEqual([w.cubes_count(p) for p in w.grooved()], [(1, 0), (1, 1), (1, 0)])
        self.assertEqual([w.cubes_count(p) for p in w.grooved(False)], [(1, 0), (2, 1), (1, 0)])


if __name__ == '__main__':
    unittest.main()
