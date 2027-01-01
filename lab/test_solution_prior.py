"""Equal-weight shortest solutions. Run python -B lab/test_solution_prior.py."""
from collections import Counter
from fractions import Fraction
from itertools import product
from functools import lru_cache
from math import comb, cos, pi, prod
import unittest

if __package__:
    from . import tilt_depth
    from .solution_size import audit, compile_maze, make_board, program, spectrum
    from .tilt_board import distances
    from .test_round_compiler import meters
    from .test_solution_size import residuals
    from .tilt_space import commands, DIRECTIONS, slide
else:
    import tilt_depth
    from solution_size import audit, compile_maze, make_board, program, spectrum
    from tilt_board import distances
    from test_round_compiler import meters
    from test_solution_size import residuals
    from tilt_space import commands, DIRECTIONS, slide


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a


def capacity(d, h):
    """Largest family of shortest words all with the same weight, h < d."""
    if not (0 <= h < d):
        raise ValueError('Use 0 <= extra < length')
    if h == 0:
        return 1
    b = min(h, d-h)
    return 2**(b-1)*fib(h-b+3)


def layer(d, i, size):
    """Centered heights of the right parity. Positive ties come first."""
    radius = min(i, d-i+d%2)
    return sorted(range(-radius, radius+1, 2), key=lambda x: (abs(x), -x))[:size]


def profile_table(d):
    """Exact maximum at every budget via centered layer sizes."""
    # A record stores the current heights' multiplicities and the cost so far.
    records = {((1,), 0)}
    for i in range(1, d+1):
        incoming = layer(d, i-1, d+1)
        outgoing = layer(d, i, d+1)
        nxt = set()
        for values, h in records:
            counts = dict(zip(incoming, values))
            row = []
            for y in outgoing[:min(len(values)+1, d-i+1)]:
                row.append(counts.get(y-1, 0)+counts.get(y+1, 0))
                nxt.add((tuple(row), h+len(row)-1))
        records = nxt
    result = [0]*(1+d*d//4)
    for (n,), h in records:
        result[h] = max(result[h], n)
    for h in range(1, len(result)):
        result[h] = max(result[h], result[h-1])
    return result


def all_cells(d):
    """Independent search. Keep all subsets, every final weight, no centering."""
    result = [0]*(1+d*d//4)
    for w in range(d+1):
        records = {((1,)+(0,)*w, 0)}
        for i in range(1, d+1):
            cells = range(max(0, w-d+i), min(i,w)+1)
            nxt = set()
            for values, h in records:
                incoming = [values[j]+(values[j-1] if j else 0) for j in cells]
                for mask in range(1, 1 << len(cells)):
                    row = [0]*(w+1)
                    for k, j in enumerate(cells):
                        if mask & (1 << k):
                            row[j] = incoming[k]
                    nxt.add((tuple(row), h+mask.bit_count()-1))
            records = nxt
        for row, h in records:
            result[h] = max(result[h], row[w])
    for h in range(1, len(result)):
        result[h] = max(result[h], result[h-1])
    return result


def machine(pieces, padding=''):
    """Each bit string chooses outer successors to retain. Padding is forced."""
    rows = []
    for choices in pieces:
        k = len(rows)
        rows.append((k+1, k+2))
        for choice in choices:
            low = len(rows)+2
            high = low+1
            if choice == '0':
                rows.extend([(low, high), (high, 0)])
            elif choice == '1':
                rows.extend([(0, low), (low, high)])
            else:
                raise ValueError('Use binary choices')
        end = len(rows)+2
        rows.extend([(0, end), (end, 0)])
    for bit in padding:
        target = len(rows)+1
        rows.append((target, 0) if bit == '0' else (0, target))
    return tuple(rows+[(0, 0)])


def best_machine(d, h):
    """Width-two construction in the closed-form regime."""
    if not 0 <= h < d:
        raise ValueError('Use 0 <= extra < length')
    if 2*h <= d:
        return machine(['']*h, '1'*(d//2-h)+'0'*((d+1)//2-h))
    b = d-h
    return machine(['']*(b-1)+[('01'*d)[:h-b]])


def winners(table, d):
    for bits in product(range(2), repeat=d):
        v = 0
        for i, bit in enumerate(bits):
            v = table[v][bit]
            if v == len(table)-1:
                assert i == d-1
                yield bits


def stern_row(h):
    row = [1, 1]
    for _ in range(h):
        row = [t for a, b in zip(row, row[1:]) for t in (a, a+b)]+[1]
    return set(row)


def alphabet_costs(q, costs):
    """Minimum weighted live-state cost for each positive word count."""
    if len(q)+1 != len(costs) or not q or min(q) < 1 or min(costs) < 0:
        raise ValueError('Supply positive alphabet sizes and one cost per layer')

    @lru_cache(None)
    def overhead(i, count):
        if i == len(q):
            return 0 if count == 1 else float('inf')
        return min(sum(costs[i+1:j])+overhead(j, count//k)
                   for j in range(i+1, len(q)+1)
                   for k in range(1, min(count, prod(q[i:j]))+1)
                   if count % k == 0)

    return {n: sum(costs)+overhead(0, n) for n in range(1, prod(q)+1)}


class EqualWeight(unittest.TestCase):
    def test_mixed_radix(self):
        q = (2, 3, 2)
        for costs in [(1, 5, 2, 1), (1, 0, 3, 1)]:
            best = {}
            for language in range(1, 1 << prod(q)):
                total = 0
                for i, cost in enumerate(costs):
                    size = prod(q[i:])
                    types = {(language >> (j*size)) & ((1 << size)-1)
                             for j in range(prod(q[:i]))}
                    total += cost*len(types-{0})
                k = language.bit_count()
                best[k] = min(total, best.get(k, total))
            self.assertEqual(best, alphabet_costs(q, costs))

    def test_arbitrary_sets(self):
        for d in range(1, 9):
            self.assertEqual(profile_table(d), all_cells(d))

    def test_language_minimum(self):
        for d in range(1, 6):
            counts = [0]*(1+d*d//4)
            for w in range(d+1):
                bits = [1 << x for x in range(2**d) if x.bit_count() == w]
                for selections in product((0, 1), repeat=len(bits)):
                    if any(selections):
                        mask = sum(a*b for a, b in zip(selections, bits))
                        h = residuals(d, mask)-1-d
                        if h < len(counts):
                            counts[h] = max(counts[h], mask.bit_count())
            for i in range(1, len(counts)):
                counts[i] = max(counts[i], counts[i-1])
            self.assertEqual(counts, profile_table(d))

    def test_bounds(self):
        for d in range(1, 13):
            table = profile_table(d)
            self.assertEqual(table[-1], comb(d, d//2))
            for h, value in enumerate(table):
                j, r = divmod(2*h, d)
                s = 2+j
                upper = (2*cos(pi/(s+1)))**(d-r)*(2*cos(pi/(s+2)))**r
                self.assertLessEqual(value, upper+1e-9)
                self.assertGreaterEqual(value, upper/(4*(s+1)*(s+2))-1e-9)
            for h in range(d):
                self.assertEqual(table[h], capacity(d, h))
                game = best_machine(d, h)
                self.assertEqual(len(game), d+1+h)
                self.assertEqual(Counter(map(sum, winners(game, d))),
                                 {d//2: capacity(d, h)})

    def test_prime_and_physical_pair(self):
        row = stern_row(8)
        self.assertEqual(sorted(row)[-2:], [50, 55])
        game = machine(['01110001'])
        self.assertEqual(len(game), 20)
        self.assertEqual(Counter(map(sum, winners(game, 10))), {5: 53})
        maze = compile_maze(game)
        self.assertEqual(audit(maze)[:2], (110, 53))
        free = maze.voxels()
        costs = [(i, v, (1-bit, bit, 0)) for i, pair in enumerate(game)
                 for bit, v in enumerate(pair) if v]
        r = Fraction(1, 300*(len(game)+len(costs)+1))
        board = make_board(len(game), costs, 0, tune=(r,r,r))
        for word in winners(game, 10):
            pos = maze.states[0]
            counts = Counter()
            for bit in word:
                for direction in commands(bit):
                    counts[direction] += 1
                    pos = slide(free, pos, direction)
            self.assertEqual(pos, maze.states[-1])
            self.assertEqual(tuple(counts[d] for d in DIRECTIONS), (30,10,20,10,25,15))
            path, i = [], 0
            for bit in word:
                j = game[i][bit]
                path.append(costs.index((i, j, (1-bit, bit, 0))))
                i = j
            measured = meters(board, path, (board.width/3,)*3)
            self.assertEqual(tuple(a-b for a,b in zip(measured, board.costs)), (10,10,0))

    def test_reencoding_hides_the_difference(self):
        ordinary, edges = program(10, 53)
        self.assertEqual(len(ordinary), 16)
        self.assertGreater(sum(n > 0 for n in spectrum(16, edges)), 1)
        axes = (1,-1,2,-2,3,-3)
        for bit in (0,1):
            self.assertEqual(Counter(tilt_depth.commands(3, bit)), Counter(axes))
        for table in (ordinary, machine(['01110001'])):
            maze = tilt_depth.compile_maze(table)
            free = maze.cells()
            reached = distances(maze.pads[0], lambda p: (
                (a, tilt_depth.slide(free, p, a)) for a in axes))
            self.assertEqual(reached[maze.pads[-1]][:2], (60, 53))


if __name__ == '__main__':
    unittest.main()
