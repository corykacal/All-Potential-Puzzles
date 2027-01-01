"""Fewest states for a prescribed number of shortest binary solutions."""
from argparse import ArgumentParser
from functools import lru_cache
from fractions import Fraction
from math import isqrt

if __package__:
    from .test_universal_compile import make_board
    from .tilt_board import distances
    from .tilt_space import DIRECTIONS, compile_maze, decode, slide
else:
    from test_universal_compile import make_board
    from tilt_board import distances
    from tilt_space import DIRECTIONS, compile_maze, decode, slide


def width(k):
    """Letters needed for k alternatives, with one letter for a forced zero."""
    return max(1, (k-1).bit_length())


def plan(length, count):
    """Return minimum states and an ordered list of local block counts."""
    if type(length) is not int or type(count) is not int or length < 1 or not 0 < count <= 2**length:
        raise ValueError('Choose a positive length d and a count from 1 to 2**d')

    @lru_cache(None)
    def best(d, c):
        w = width(c)
        answer = w-1, (c,)+(1,)*(d-w)
        for k in range(2, isqrt(c)+1):
            if c % k or width(k)+width(c//k) > d:
                continue
            loss, suffix = best(d-width(k), c//k)
            answer = min(answer, (width(k)-1+loss, (k,)+suffix))
        return answer

    loss, parts = best(length, count)
    return length+1+loss, parts


def max_odd(length, extra):
    """Largest odd number of shortest words within length+1+extra states."""
    if type(length) is not int or type(extra) is not int or length < 1 or extra < 0:
        raise ValueError('Choose a positive depth and nonnegative state allowance')
    if extra >= length-1:
        return 2**length-1
    if extra == 0:
        return 1
    b = min(extra, length-extra)
    q, r = divmod(extra+b, b)
    return (2**q-1)**(b-r)*(2**(q+1)-1)**r


def program(length, count):
    """A table with restart and the corresponding labeled acyclic choices.

    The first state is zero and the last state wins. The edge list keeps
    parallel choices separate, even when both bits have the same effect.
    """
    states, parts = plan(length, count)
    result = from_blocks(parts)
    if len(result[0]) != states:
        raise AssertionError('State lower bound disagrees with construction')
    return result


def from_blocks(parts):
    """Compile a supplied list of local counts, without searching for a split."""
    if not parts or any(type(c) is not int or c < 1 for c in parts):
        raise ValueError('Use a nonempty list of positive block sizes')
    table, edges = [], []
    for c in parts:
        layer = [c]
        for i in reversed(range(width(c))):
            half = 2**i
            rows = [(min(half, q), max(0, q-half)) for q in layer]
            nxt = sorted({x for row in rows for x in row if x})
            offset = len(table)+len(layer)
            for row in rows:
                u = len(table)
                targets = tuple(offset+nxt.index(x) if x else 0 for x in row)
                edges.extend((u, v, bit) for bit, v in enumerate(targets) if v)
                table.append(targets)
            layer = nxt
    table.append((0, 0))
    return tuple(table), tuple(edges)


def compile_both(length, count):
    table, edges = program(length, count)
    # The two side meters read the number of 0 and 1 letters respectively.
    choices = [(u, v, (1-bit, bit, 0)) for u, v, bit in edges]
    r = Fraction(1, 300*(len(table)+len(edges)+1))
    return compile_maze(table), make_board(len(table), choices, 0, tune=(r, r, r)), edges


def audit(maze):
    """Count shortest words by physical search with all six commands."""
    free = maze.voxels()
    distances_by_cell = distances(maze.states[0], lambda p: (
        (direction, slide(free, p, direction)) for direction in DIRECTIONS))
    end = maze.states[-1]
    length, count, _ = distances_by_cell[end]
    word = []
    while distances_by_cell[end][2] is not None:
        end, action = distances_by_cell[end][2]
        word.append(action)
    bits, at_pad = decode(reversed(word))
    if not at_pad or len(bits)*11 != length:
        raise AssertionError('Unexpected tilt shortcut')
    return length, count, ''.join(map(str, bits))


def spectrum(states, edges):
    """Number of paths to the goal for each possible number of one letters."""
    counts = [[] for _ in range(states)]
    counts[0] = [1]
    for u, v, bit in edges:
        while len(counts[v]) <= len(counts[u]):
            counts[v].append(0)
        for i, n in enumerate(counts[u]):
            counts[v][i+bit] += n
    return tuple(counts[-1])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('length', type=int)
    parser.add_argument('count', type=int)
    parser.add_argument('--audit', action='store_true', help='search the generated voxel maze')
    args = parser.parse_args()
    size, blocks = plan(args.length, args.count)
    maze, board, edges = compile_both(args.length, args.count)
    print('minimum states', size, 'block counts', *blocks)
    print('maze segments', len(maze.segments), 'room/shaft boxes', len(board.boxes))
    print('sphere radius', board.width/3, 'base charges', *board.costs)
    print('solutions by number of ones', *spectrum(size, edges))
    if args.audit:
        result = audit(maze)
        if result[:2] != (11*args.length, args.count):
            raise AssertionError('Tilt search disagrees')
        print('minimum tilts, count, one decoded winner', *result)
