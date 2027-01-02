"""Checks beside the Lean proofs listed in research/lean_coverage.md.

The peg table and the prices of blind boards are computed here again without the certificates
used in Lean. Real cord words, sliding beads and lists of lost calls take their place. The last
class evaluates the abstract laws in exact fractions.
"""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import re
from unittest import TestCase, main

NOTE = Path(__file__).resolve().parent.parent / 'research' / 'lean_coverage.md'


# Fifteen pairings of ten positions. 0 opens a bracket and 1 closes it.
PAIRINGS = """
0000011111  0000111101  0001110011  0011000111  0100001111
0000110111  0001001111  0001101101  0001100111  0010011101
0011010011  0011001101  0100110011  0100100111  0100011011
""".split()


def brackets(word):
    opened, pairs = [], []
    for place, mark in enumerate(word):
        if mark == '0':
            opened.append(place)
        else:
            pairs.append((opened.pop(), place))
    assert not opened
    return pairs


# Pegs. A word is a list of turns (peg, sign) and a cord is free when it cancels to nothing.

def free(word):
    left = []
    for peg, sign in word:
        if left and left[-1] == (peg, -sign):
            left.pop()
        else:
            left.append((peg, sign))
    return not left


def turns(order, sign):
    return [(peg, 1) for peg in order] if sign > 0 else [(peg, -1) for peg in reversed(order)]


def pair(signs, tag):
    """Two pegs whose order on each pass is given by one bit."""
    return [turn for sign, bit in zip(signs, tag) for turn in turns((1, 0) if bit else (0, 1), sign)]


def triple(signs, above, below, side):
    """Three pegs. Pegs 0 and 1 share the lower split. Peg 2 leaves at the upper one."""
    word = []
    for sign, high, low in zip(signs, above, below):
        near = (1, 0) if low else (0, 1)
        word += turns((2, *near) if bool(high) != side else (*near, 2), sign)
    return word


def deepest(signs):
    """Longest chain of splits for which two pegs always release and three always hold."""
    n = len(signs)
    tags = [(0,)+rest for rest in product((0, 1), repeat=n-1) if free(pair(signs, (0,)+rest))]
    near = [0]*len(tags)
    for i, j in combinations(range(len(tags)), 2):
        held = [not free(triple(signs, tags[a], tags[b], side))
                for a, b in ((i, j), (j, i)) for side in (False, True)]
        assert len(set(held)) == 1
        if held[0]:
            near[i] |= 1 << j
            near[j] |= 1 << i

    best = 0

    def grow(size, room):
        """Largest clique, with a greedy colouring as the bound."""
        nonlocal best
        best = max(best, size)
        classes, rest, colour = [], room, 0
        while rest:
            colour += 1
            free_here = rest
            while free_here:
                v = free_here.bit_length()-1
                classes.append((v, colour))
                rest &= ~(1 << v)
                free_here &= ~(1 << v) & ~near[v]
        for v, colour in reversed(classes):
            if size+colour <= best:
                return
            grow(size+1, room & near[v])
            room &= ~(1 << v)

    grow(0, (1 << len(tags))-1)
    return best


class Pegs(TestCase):
    def test_every_schedule_through_ten_passes(self):
        """Depth of the best tree, and the depth reached without alternating signs."""
        for n, depth, other in ((2, 1, 0), (4, 2, 1), (6, 3, 2), (8, 8, 4), (10, 15, 8)):
            reached = {}
            for rest in product((1, -1), repeat=n-1):
                signs = (1,)+rest
                if sum(signs):
                    self.assertFalse(free([(0, sign) for sign in signs]))
                else:
                    reached[signs] = deepest(signs)
            self.assertEqual(depth, reached.pop((1, -1)*(n//2)))
            self.assertEqual(other, max(reached.values(), default=0))

    def test_fifteen_pairings_meet_every_string(self):
        """Every string of five zeros and five ones agrees with one of the pairings."""
        pairings = [brackets(word) for word in PAIRINGS]
        self.assertEqual((15, 15), (len(pairings), len({tuple(pairs) for pairs in pairings})))
        for ones in combinations(range(10), 5):
            self.assertTrue(any(all((a in ones) != (b in ones) for a, b in pairs) for pairs in pairings))
        if NOTE.is_file():
            self.assertTrue(set(PAIRINGS) <= set(re.findall(r'[01]{10}', NOTE.read_text(encoding='utf-8'))))

    def test_a_split_used_twice_lets_three_pegs_go(self):
        signs, tag = (1, -1, 1, -1), (0, 0, 1, 1)
        self.assertTrue(free(pair(signs, tag)))
        self.assertTrue(free(triple(signs, tag, tag, False)))


# Boards. A board is a goal with one table of moves for each call.

def slides(cells, goal):
    """Full slides in both directions of every axis. Calls are (axis, step)."""
    cells = set(cells)
    table = {}
    for call in ((axis, step) for axis in range(len(goal)) for step in (1, -1)):
        moves = table[call] = {}
        for cell in cells:
            at = cell
            while True:
                to = tuple(x+call[1]*(i == call[0]) for i, x in enumerate(at))
                if to not in cells:
                    break
                at = to
            moves[cell] = at
    return goal, table


def survives(board, script, losses):
    """Try every way to lose calls, one list of missed places at a time."""
    goal, table = board
    for count in range(losses+1):
        for lost in combinations(range(len(script)), count):
            for start in next(iter(table.values())):
                at = start
                for place, call in enumerate(script):
                    if place not in lost:
                        at = table[call][at]
                if at != goal:
                    return False
    return True


def cheapest(board, losses, calls=None, cap=40):
    """Shortest script and all scripts of that length, built from the last call backwards.
    A row keeps, for each cell, how many losses would spoil the rest of the script."""
    goal, table = board
    cells = sorted(next(iter(table.values())))
    place = {cell: i for i, cell in enumerate(cells)}
    moves = {call: [place[to[cell]] for cell in cells] for call, to in table.items()
             if calls is None or call in calls}
    top = losses+1
    layer = {tuple(top if cell == goal else 0 for cell in cells): [()]}
    seen = set(layer)
    for length in range(cap):
        for row, scripts in layer.items():
            if min(row) == top:
                return length, scripts
        following = {}
        for row, scripts in layer.items():
            for call, to in moves.items():
                new = tuple(min(top, row[i]+1, row[to[i]]) for i in range(len(cells)))
                if new not in seen:
                    following.setdefault(new, []).extend((call, *script) for script in scripts)
        seen.update(following)
        layer = following
    raise AssertionError('no script')


def price(board, losses, calls=None):
    """Length of a shortest script, or None when no script works."""
    goal, table = board
    cells = sorted(next(iter(table.values())))
    place = {cell: i for i, cell in enumerate(cells)}
    moves = [[place[to[cell]] for cell in cells] for call, to in table.items()
             if calls is None or call in calls]
    top, length = losses+1, 0
    layer = {tuple(top if cell == goal else 0 for cell in cells)}
    seen = set(layer)
    while layer and not any(min(row) == top for row in layer):
        layer = {tuple(min(top, x+1, row[i]) for x, i in zip(row, to)) for row in layer for to in moves}-seen
        seen |= layer
        length += 1
    return length if layer else None


def bypass(size):
    """The cells of the Lean file BypassBoard, from its formula."""
    last = (size+1)//2
    return [(x, y) for y in range(-1, last+1) for x in range(2*last+3)
            if (0 <= y < last and (x < 2*y and x % 2 == 0 or 2*y <= x <= 2*y+3)) or y == last
            or (y == -1 and size % 2 == 0 and x <= 1)], (2*last+2, last)


def towards(cells, goal):
    """The call towards the goal on each axis."""
    return [(axis, 1 if any(cell[axis] < goal[axis] for cell in cells) else -1) for axis in range(len(goal))]


def single(cells, goal):
    """The goal is a corner and no other cell blocks every call towards it."""
    for axis, step in towards(cells, goal):
        if any((cell[axis]-goal[axis])*step > 0 for cell in cells):
            return False
    return not any(cell != goal and all(
        tuple(x+step*(i == axis) for i, x in enumerate(cell)) not in cells
        for axis, step in towards(cells, goal)) for cell in cells)


def boards(shape):
    """All sets of cells in a box, with each goal, on which every axis varies."""
    box = list(product(*map(range, shape)))
    for mask in range(1, 1 << len(box)):
        cells = {cell for i, cell in enumerate(box) if mask >> i & 1}
        if all(len({cell[axis] for cell in cells}) > 1 for axis in range(len(shape))):
            for goal in sorted(cells):
                yield cells, goal


def together(first, second):
    """Two separate boards. A call of one leaves the other alone."""
    (g, a), (h, b) = first, second
    cells = list(product(next(iter(a.values())), next(iter(b.values()))))
    table = {(0, call): {(x, y): (to[x], y) for x, y in cells} for call, to in a.items()}
    table |= {(1, call): {(x, y): (x, to[y]) for x, y in cells} for call, to in b.items()}
    return (g, h), table


RETREAT = slides([(x, y, z) for z, layer in enumerate(('o.. o.. ...', 'o.. oo. ...', 'ooo .oo ..G'))
                  for y, row in enumerate(layer.split()) for x, mark in enumerate(row) if mark != '.'],
                 (2, 2, 2))


class Boards(TestCase):
    def test_eleven_chambers(self):
        forward = {(axis, 1) for axis in range(3)}
        self.assertEqual(11, len(RETREAT[1][0, 1]))
        for losses in range(5):
            length, scripts = cheapest(RETREAT, losses)
            self.assertEqual(3*losses+4, length)
            self.assertEqual({1}, {sum(step < 0 for _, step in script) for script in scripts})
            self.assertEqual(3*losses+5, cheapest(RETREAT, losses, forward)[0])
            if losses < 3:
                for script in scripts:
                    self.assertTrue(survives(RETREAT, script, losses))
                    self.assertFalse(survives(RETREAT, script, losses+1))

    def test_bypass_changes_its_best_plan(self):
        drawn = ('oooo.....', 'o.oooo...', 'o.o.oooo.', 'ooooooooG')
        self.assertEqual({(x, y) for y, row in enumerate(drawn) for x, mark in enumerate(row) if mark != '.'},
                         set(bypass(5)[0]))
        for size in range(3, 8):
            board = slides(*bypass(size))
            for losses in range(3):
                self.assertEqual(min(3*losses+3, size+2*losses), price(board, losses))
                self.assertEqual(size+2*losses, price(board, losses, {(0, 1), (1, 1)}))

    def test_slope_theorem_on_small_boards(self):
        """Every board in a cube of side two and in a rectangle of two by four cells."""
        kinds = [0, 0]
        for shape in ((2, 2, 2), (2, 4)):
            axes = len(shape)
            for cells, goal in boards(shape):
                board, one = slides(cells, goal), single(cells, goal)
                kinds[one] += 1
                reach = max(sum(abs(a-b) for a, b in zip(cell, goal)) for cell in cells)
                before = None
                for losses in range(3):
                    now = price(board, losses)
                    if one:
                        self.assertTrue(axes*(losses+1) <= now <= axes*losses+axes*reach)
                        self.assertTrue(before is None or before+axes <= now)
                    elif now is not None:
                        self.assertLessEqual((axes+1)*(losses+1), now)
                    before = now
        self.assertEqual([1080, 744], kinds)

    def test_plane_theorem_on_small_boards(self):
        """Every board in a square of side three. H is the price of calls towards the goal."""
        solved = [0, 0]
        for cells, goal in boards((3, 3)):
            corner = all((cell[axis]-goal[axis])*step <= 0 for cell in cells
                         for axis, step in towards(cells, goal))
            board = slides(cells, goal)
            alone = price(board, 0, set(towards(cells, goal))) if corner else None
            for losses in range(2):
                now = price(board, losses)
                if losses == 0 and now is not None:
                    solved[alone is not None] += 1
                if alone is not None:
                    self.assertTrue(min(3*losses+3, alone+2*losses) <= now <= alone+2*losses)
                elif now is not None:
                    self.assertLessEqual(3*losses+3, now)
        self.assertEqual([348, 424], solved)

    def test_prices_add_on_separate_boards(self):
        corner = slides([(0, 0), (1, 0), (1, 1)], (1, 1))
        bend = slides([(0, 0), (0, 1), (1, 1), (2, 1)], (2, 1))
        track = slides([(0,), (1,), (2,)], (2,))
        for a, b in ((corner, track), (bend, track), (corner, bend)):
            for losses in range(3):
                both = together(a, b)
                length, scripts = cheapest(both, losses)
                self.assertEqual(cheapest(a, losses)[0]+cheapest(b, losses)[0], length)
                self.assertTrue(survives(both, scripts[0], losses))

    def test_no_shorter_script_by_direct_trial(self):
        corner = slides([(0, 0), (1, 0), (1, 1)], (1, 1))
        track = slides([(0,), (1,)], (1,))
        both = together(corner, track)
        length = cheapest(both, 1)[0]
        for short in range(length):
            self.assertFalse(any(survives(both, script, 1) for script in product(both[1], repeat=short)))


# Abstract laws. Lean proves consequences of the laws, so a slip in a law would be silent.

SAMPLE = [F(n, d) for n, d in ((-7, 3), (-1, 1), (0, 1), (1, 5), (1, 2), (3, 5), (1, 1), (2, 1), (9, 4))]
WEIGHTS = [F(1, 5), F(1, 2), F(2, 3)]


def mix(t, x, y):
    return (1-t)*x+t*y


class Laws(TestCase):
    def test_survival_scale(self):
        """Survival.Scale with zero 0, half 1/2, one 1 and shift t x = (1+x-t)/2."""
        half = F(1, 2)

        def shift(t, x):
            return (1+x-t)/2
        self.assertTrue(0 <= half <= 1 and half != 0)
        for t, x, y in product(WEIGHTS, SAMPLE, SAMPLE):
            self.assertEqual(x, mix(t, x, x))
            for a, b in product(SAMPLE, SAMPLE):
                if x <= a and y <= b:
                    self.assertLessEqual(mix(t, x, y), mix(t, a, b))
                    self.assertEqual(mix(t, x, y) == mix(t, a, b), (x, y) == (a, b))
                s = WEIGHTS[0]
                self.assertEqual(mix(t, mix(s, x, y), mix(s, a, b)), mix(s, mix(t, x, a), mix(t, y, b)))
            for u in SAMPLE:
                self.assertEqual(shift(u, mix(t, x, y)), mix(t, shift(u, x), shift(u, y)))
                self.assertEqual(shift(mix(t, x, y), u), mix(t, shift(x, u), shift(y, u)))
        for t, x in product(SAMPLE, SAMPLE):
            self.assertEqual(half <= shift(t, x), t <= x)
            if 0 <= t <= half and 0 <= x <= half:
                self.assertTrue(0 <= shift(t, x) <= 1)

    def test_five_survival_model(self):
        """FiveSurvival.Model holds for one machine that stops and one that never does."""
        g = F(3, 5)
        stop = {'z': [{'u': g, 'z': 1-g}], 'v': [{'u': g, 'z': 1-g}], 'u': [{'u': F(1)}, {'u': g, 'h': 1-g}],
                'h': [{'u': g, 'h': F(1, 5), 'z': F(1, 5)}]}
        on = {'z': [{'u': g, 'z': 1-g}], 'v': [{'u': g, 'z': 1-g}], 'u': [{'u': F(1)}], 'h': [{'u': g, 'h': 1-g}]}
        for actions, b, u, halts in ((stop, F(5), F(1), True), (on, F(5, 2), F(0), False)):
            self.assertTrue(g <= 1 < 2*g and b >= 2)
            self.assertIn({'u': g, 'z': 1-g}, actions['z'])
            reached = []
            for k in range(6):
                code = {'z': F(0), 'u': u, 'v': F(0), 'h': F(1)}
                self.assertTrue(0 <= u <= 2)
                reached.append(u == 2)
                best = {i: min(sum(p*code[j] for j, p in row.items()) for row in rows)
                        for i, rows in actions.items()}
                self.assertTrue(all(sum(row.values()) == 1 and row.get('u', 0) >= g
                                    for rows in actions.values() for row in rows))
                offset = b*best['z']
                u = b*best['u']-offset
                self.assertEqual((0, u, 0, 1), tuple(b*best[i]-offset for i in 'zuvh'))
            self.assertEqual([False]+[halts]*5, reached)

    def test_cone_arithmetic(self):
        """ShellLift.Scalar for ordinary fractions."""
        for a, b, c in product(SAMPLE, repeat=3):
            self.assertEqual(a-b <= c, a <= b+c)
            self.assertEqual(a, (a+b)+-b)
            if a <= b:
                self.assertTrue(c+a <= c+b and -b <= -a)
                self.assertTrue(c < 0 or c*a <= c*b)
            if c > 0:
                self.assertEqual(a/c <= b, a <= c*b)

    def test_departure_clock(self):
        """Departure.Clock on the unit interval with the two formulas of its comment."""
        def progress(s, t):
            return min(F(1), max(F(0), (3*t-s)/(3-2*s)))

        def degree(s, t):
            return min(s, 3*t, 3*(1-t))
        grid = [F(i, 12) for i in range(13)]
        for s, t in product(grid, grid):
            self.assertTrue(0 <= progress(s, t) <= 1 and 0 <= degree(s, t) <= 1)
            self.assertEqual((0, 1, 0, 0), (progress(s, F(0)), progress(s, F(1)), degree(s, F(0)), degree(s, F(1))))
            self.assertEqual((t, 0), (progress(F(0), t), degree(F(0), t)))
        for t in grid:
            self.assertTrue(t > F(1, 3) or progress(F(1), t) == 0)
            self.assertTrue(not F(1, 3) <= t <= F(2, 3) or degree(F(1), t) == 1)
            self.assertTrue(t < F(2, 3) or progress(F(1), t) == 1)


if __name__ == '__main__':
    main()
