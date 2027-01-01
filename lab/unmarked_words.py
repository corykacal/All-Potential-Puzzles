"""Generate and compare gates whose crossing labels are hidden.

python -B lab/unmarked_words.py
python -B lab/unmarked_words.py --compare 8 0125 0134 --model
python -B lab/unmarked_words.py --search 10
"""
from argparse import ArgumentParser
from itertools import combinations, product
import json

if __package__:
    from .return_words import distances
else:
    from return_words import distances


def ring(n, marked):
    """Zero-based vertices. First n handles are edges, last n are private."""
    chosen = set(marked)
    if n < 3 or not chosen <= set(range(n)):
        raise ValueError('Use a cycle of length >= 3 with valid marks.')
    return [[int(j in (i, (i-1) % n)) for j in range(n)]
            + [int((i == j) != (j in chosen)) for j in range(n)]
            for i in range(n)]


def grid(rook):
    """Sixteen settings from rows and columns, or translated triples."""
    cells = [(i, j) for i in range(4) for j in range(4)]
    if rook:
        return [[int(i == a) for a in range(4)] + [int(j == b) for b in range(4)]
                + [int((i, j) == c) for c in cells] for i, j in cells]
    return [[int(((i-a) % 4, (j-b) % 4) in ((0, 0), (1, 0), (1, 1)))
             for a, b in cells] for i, j in cells]


def compact_grid(half_steps):
    """Rook distances re-encoded on 16 integer or 15 half-step handles."""
    settings = []
    for i, j in product(range(4), repeat=2):
        if half_steps:
            ordinary = range(1, 4)
            pose = [0.5 if a == b == 0 else int(a == 0 and b != m)
                    for a, b in [(i, j), (j, i)] for m in ordinary]
        else:
            ordinary = range(4)
            pose = []
        below = {j: ordinary[(k+1) % len(ordinary)] for k, j in enumerate(ordinary)}
        pose += [int(i == a)*(1+int(j == a)) for a in ordinary]
        pose += [int(j == b)*(1+int(i == below[b])) for b in ordinary]
        pose += [int((i, j) == (a, b)) for a, b in product(ordinary, repeat=2)
                 if a not in (b, below[b])]
        settings.append(pose)
    return settings


def copies(settings, count):
    """Embed every copy on disjoint handles, leaving all other handles down."""
    width = len(settings[0])
    return [[0]*(i*width) + row + [0]*((count-1-i)*width)
            for i in range(count) for row in settings]


def autocorrelation(n, marked):
    s = set(marked)
    return tuple(sum((x+d) % n in s for x in s) for d in range(n))


def canonical(n, marked):
    return min(tuple(sorted((a + sign*x) % n for x in marked))
               for a in range(n) for sign in (1, -1))


def hidden_pairs(n):
    seen = {}
    for size in range(n+1):
        for marks in combinations(range(n), size):
            if canonical(n, marks) == marks:
                seq = autocorrelation(n, marks)
                group = seen.setdefault(seq, [])
                for old in group:
                    yield old, marks
                group.append(marks)


def first_difference(n, left, right):
    """Earliest budget and signed count difference. All prices are one."""
    if len(left) != len(right):
        raise ValueError('Compare the same number of marked positions.')
    p, q = [int(i in left) for i in range(n)], [int(i in right) for i in range(n)]
    diffs = []
    for j in range(1, n+1):
        p, q = [[v[(i-1) % n]+v[(i+1) % n] for i in range(n)] for v in (p, q)]
        delta = sum(p[i] for i in left)-sum(q[i] for i in right)
        if delta:
            base = 3+2*(len(left)+1)
            if j % 2:
                diffs.append((base+5*j+7, -(j+1)*delta))
            else:
                diffs.append((base+5*j, delta))
    return min(diffs, default=None)


def births(settings, budget):
    """Count components by first affordable budget using exact prefix counts."""
    d = [[v[0] for v in row] for row in distances(settings, [[1]*len(settings[0])])]
    result = {}
    active = {(i, 3+d[0][i]): 1 for i in range(1, len(d))}
    odd = True
    while active:
        following = {}
        for (i, cost), count in active.items():
            total = cost+d[i][0]
            if total > budget:
                continue
            if odd:
                result[total] = result.get(total, 0)+count
            for j in range(1, len(d)):
                if j != i:
                    key = j, cost+1+d[i][j]
                    following[key] = following.get(key, 0)+count
        active, odd = following, not odd
    return dict(sorted(result.items()))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--compare', nargs=3, metavar=('N', 'A', 'B'), default=['8', '0125', '0134'],
                      help='Two equal-sized sets of marked positions, one digit per position')
    mode.add_argument('--search', type=int, help='Enumerate ambiguous pairs up to this cycle size')
    mode.add_argument('--grids', action='store_true', help='Compare the two 16-setting tables')
    parser.add_argument('--budget', type=int, default=49)
    parser.add_argument('--copies', type=int, default=1, help='Replicate each grid on disjoint handles')
    parser.add_argument('--model', action='store_true', help='Include the handle settings')
    args = parser.parse_args()
    if args.copies < 1 or (args.copies != 1 and not args.grids):
        parser.error('Use --grids and a positive number of copies.')
    if args.search is not None:
        print(json.dumps({n: list(hidden_pairs(n)) for n in range(3, args.search+1)}))
    else:
        report = {}
        if args.grids:
            boards = [copies(grid(rook), args.copies) for rook in (True, False)]
        else:
            n, x, y = args.compare
            try:
                n, left, right = int(n), set(map(int, x)), set(map(int, y))
                boards = [ring(n, marks) for marks in (left, right)]
                report['first_difference'] = first_difference(n, left, right)
                report['same_up_to_relabeling'] = canonical(n, left) == canonical(n, right)
            except ValueError as error:
                parser.error(str(error))
        report['births'] = [births(board, args.budget) for board in boards]
        if args.model:
            report['settings'] = boards
            if args.grids:
                report['rook_integer'] = copies(compact_grid(False), args.copies)
                report['rook_half_steps'] = copies(compact_grid(True), args.copies)
        print(json.dumps(report, indent=2))
