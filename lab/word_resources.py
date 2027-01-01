"""Equal-cost words, maximal chains and compiled table prices. No output files."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt

if __package__:
    from . import tilt_depth
    from .test_universal_compile import make_board
    from .test_round_compiler import meters
    from .tilt_board import distances
else:
    import tilt_depth
    from test_universal_compile import make_board
    from test_round_compiler import meters
    from tilt_board import distances


def price_tags(q):
    """Erdos-Turan integers, written in three digits."""
    if type(q) is not int or q < 1:
        raise ValueError('Use a positive alphabet size')
    p = max(q+1, 3)
    while any(p % j == 0 for j in range(2, isqrt(p)+1)):
        p += 1
    base = 1
    while base**3 < 2*p*p:
        base += 1
    return tuple(tuple(v//base**j % base for j in range(3))
                 for i in range(1, q+1) for v in [2*p*i+i*i % p])


def collision(tags):
    """Return two conflicting unordered pairs of letter indices, if any."""
    seen = {}
    for i, j in combinations_with_replacement(range(len(tags)), 2):
        cost = tuple(a+b for a, b in zip(tags[i], tags[j], strict=True))
        if cost in seen:
            return seen[cost], (i, j)
        seen[cost] = i, j
    return None


def compare_bound(d, states, count):
    """Negative means strict inequality, zero means equality. All integers."""
    h = states-d-1
    if h < 0:
        raise ValueError('Not enough states for one shortest word')
    return 9**d * 4**h * count**10 - 64**d * 81**h


def price_census(prices, d):
    """All subfamilies of prefix cells per target. Intended for tiny examples."""
    groups = defaultdict(list)
    for word in product(prices, repeat=d):
        groups[sum(word)].append([(i, sum(word[:i])) for i in range(1, d)])
    tested, violations = 0, 0
    for paths in groups.values():
        cells = {v: i for i, v in enumerate(sorted(set().union(*paths)))}
        if len(cells) > 18:
            raise ValueError('Census limited to 18 optional cells per target')
        counts = [0]*(1 << len(cells))
        for path in paths:
            counts[sum(1 << cells[v] for v in path)] += 1
        # Subset sums count words whose entire prefix set is available.
        for i in range(len(cells)):
            bit = 1 << i
            for start in range(bit, len(counts), bit*2):
                for j in range(start, start+bit):
                    counts[j] += counts[j-bit]
        tested += len(counts)
        for mask, count in enumerate(counts):
            if count and compare_bound(d, mask.bit_count()+2, count) > 0:
                violations += 1
    return tested, violations


def shifted_families(rank):
    """Generate every order ideal under replacing an element with a smaller one."""
    index = {cell: i for i, cell in enumerate(rank)}
    pieces = [0]
    for i, cell in enumerate(rank):
        deps = 0
        for j, x in enumerate(cell):
            if x > 0 and x-1 not in cell:
                prev = cell[:j]+(x-1,)+cell[j+1:]
                deps |= 1 << index[prev]
        pieces += [mask | (1 << i) for mask in pieces if mask & deps == deps]
    return [tuple(i for i in range(len(rank)) if m >> i & 1) for m in pieces]


def boolean_optima(d):
    """Max full chains for each family size via JLR compression, up to d=6."""
    if not 1 <= d <= 6:
        raise ValueError('Tiny shifted-family search requires 1 <= d <= 6')
    previous = [()]
    records = {(1,): 1}
    for depth in range(1, d+1):
        rank = list(combinations(range(d), depth))
        ideals = shifted_families(rank)
        pred = [[previous.index(cell[:i]+cell[i+1:]) for i in range(depth)]
                for cell in rank]
        new = {}
        for counts, cost in records.items():
            sums = [sum(counts[i] for i in parents) for parents in pred]
            for allowed in ideals:
                if not allowed:
                    continue
                v = [0]*len(rank)
                for j in allowed:
                    v[j] = sums[j]
                v = tuple(v)
                size = cost+len(allowed)
                if size < new.get(v, 2**d+1):
                    new[v] = size
        previous, records = rank, new
    result = [0]*(2**d+1)
    for (count,), size in records.items():
        result[size] = max(result[size], count)
    for size in range(1, len(result)):
        result[size] = max(result[size-1], result[size])
    return result


def tower(blocks):
    """One ideal per prefix subset in each block. Letter numbers start at zero."""
    if not blocks or any(k not in (2, 3) for k in blocks):
        raise ValueError('Specify nonempty two- and three-letter blocks')
    edges, base = [], 0
    for width in blocks:
        for mask in range((1 << width)-1):
            for letter in range(width):
                bit = 1 << letter
                if not mask & bit:
                    edges.append((base+mask, base+mask+bit, letter))
        base += (1 << width)-1
    return base+1, edges


def adjacent_swaps(letters):
    """Accept all disjoint swaps of neighbors of one given word."""
    if not letters or any(x == y for x, y in zip(letters, letters[1:])):
        raise ValueError('Use a nonempty word with distinct neighbors')
    edges = []
    for i, letter in enumerate(letters):
        source = 2*i
        target = min(2*i+2, 2*len(letters)-1)
        edges.append((source, target, letter))
        if i+1 < len(letters):
            # Intermediate odd station must consume the skipped letter next.
            edges.append((source, source+1, letters[i+1]))
            edges.append((source+1, min(source+4, 2*len(letters)-1), letter))
    return 2*len(letters), edges


def station_costs(graph):
    """Count words without enumerating them and check their common price."""
    n, edges = graph
    rows = [[] for _ in range(n)]
    for u, v, a in edges:
        assert u < v and 0 <= a < 3
        rows[u].append((v, a))
    ways, prices = [0]*n, [None]*n
    ways[0], prices[0] = 1, (0, 0, 0)
    for u, row in enumerate(rows):
        assert len(set(a for v, a in row)) == len(row)
        for v, a in row:
            charge = tuple(k+(i == a) for i, k in enumerate(prices[u]))
            assert prices[v] is None or prices[v] == charge
            ways[v] += ways[u]
            prices[v] = charge
    return n, len(edges), n+15*len(edges)+2, ways[-1], prices[-1]


def binary_table(n, edges):
    """00, 01, 10 select the three commands. Invalid choices restart."""
    rows = [[0, 0] for _ in range(n)]
    for u, v, letter in edges:
        high, low = divmod(letter, 2)
        if not rows[u][high]:
            rows[u][high] = len(rows)
            rows.append([0, 0])
        rows[rows[u][high]][low] = v
    return rows


def audit_tower(blocks):
    """Check geometry in memory. Cap work by testing only small towers."""
    if sum(blocks) > 10:
        raise ValueError('Use total length at most ten for the physical audit')
    n, edges = tower(blocks)
    counts = tuple(sum(j < k for k in blocks) for j in range(3))
    nu = Fraction(1, 300*(n+len(edges)+1))
    priced = [(u, v, tuple(int(i == a) for i in range(3))) for u, v, a in edges]
    board = make_board(n, priced, counts[2], tune=(nu,)*3)
    table = binary_table(n, edges)
    maze = tilt_depth.compile_maze(table)
    free = maze.cells()
    axes = [1, -1, 2, -2, 3, -3]
    shortest = distances(maze.pads[0], lambda p: (
        (a, tilt_depth.slide(free, p, a)) for a in axes))[maze.pads[n-1]][:2]
    arrow = {(u, a): (v, i) for i, (u, v, a) in enumerate(edges)}
    tested = 0
    for orders in product(*(permutations(range(k)) for k in blocks)):
        u, path, cmds = 0, [], []
        for order in orders:
            for letter in order:
                u, i = arrow[u, letter]
                path.append(i)
                for bit in divmod(letter, 2):
                    cmds.extend(tilt_depth.commands(3, bit))
        pos = maze.pads[0]
        for a in cmds:
            pos = tilt_depth.slide(free, pos, a)
        assert pos == maze.pads[n-1] and u == n-1
        assert all(Counter(cmds)[axis] == 2*sum(blocks) for axis in axes)
        actual = meters(board, path, (nu,)*3)
        assert tuple(v-o for v, o in zip(actual, board.costs)) == tuple(2*c for c in counts)
        tested += 1
    assert shortest == (12*sum(blocks), tested)
    assert compare_bound(sum(blocks), n, tested) == 0
    return dict(states=n, edges=len(edges), charges=counts, boxes=len(board.boxes),
                binary_states=len(table), voxels=len(free), tilts=shortest[0], words=tested)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('blocks', type=int, nargs='*', default=[2, 3, 2])
    parser.add_argument('--boolean', type=int)
    args = parser.parse_args()
    if args.boolean:
        answers = boolean_optima(args.boolean)
        print('states and full-chain records', [(s, x) for s, x in enumerate(answers)
                                                 if s and x > answers[s-1]])
    else:
        print(audit_tower(args.blocks))
