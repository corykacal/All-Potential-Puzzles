"""Machines made of three bars that only object in pairs, for research/three_mazes.md and research/one_maze.md.

A machine is three finite sets of allowed integer pairs, the flat mazes xy, xz and yz, plus the names of its stations.
A pose (x,y,z) is legal when each of its three shadows is allowed. One step moves one bar by one.

book(k, arcs)        the fixed seven-cell gate with a drawing in four pages on k spine points
direct(n, edges)     one spine point per vertex, by searching an order and pages (None if the search fails)
route(n, edges)      any graph with loops and parallel edges, by mirrored merges, travel O(m log m)
one_maze(n, edges)   any graph with one free maze and two fixed combs, travel 3n-5, 3n-5 and 2 for a simple graph
houses(), lifts(a, b), long_cube()   the examples of the notes

Run  python -B lab/three_mazes.py  for the three houses, with  --lifts  or  --long  for the other examples. Or give a
graph such as  5 01 02 03 04 12 13 14 23 24 34  with  --one,  --gate  or  --route  to choose the construction.
"""
from collections import deque, namedtuple
from itertools import combinations
import random
import sys

GATE = frozenset({(0, -1), (1, -1), (1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0)})
PAGES = 'NSEW'
# name maps a station to the set of its poses. info holds the drawing that was used.
Machine = namedtuple('Machine', 'xy xz yz stations info')


def gate(south, north, west, east):
    """The fixed third face, cut to the window. It is a plus without its centre, with three of the four inner corners."""
    return set(GATE) | {(y, 0) for y in range(-south, north+1) if abs(y) > 1} \
        | {(0, z) for z in range(-west, east+1) if abs(z) > 1}


def heights(arcs):
    """Lowest heights: 2 between neighbours, otherwise 3, and 2 above every arc inside on the same page."""
    done = []
    for i in sorted(range(len(arcs)), key=lambda i: (arcs[i][1]-arcs[i][0], i)):
        p, q, page = arcs[i]
        if not p < q or page not in PAGES:
            raise ValueError('an arc is (p, q, page) with p < q')
        h = 2 if q == p+1 else 3
        for j, top in done:
            a, b, other = arcs[j]
            if other != page or b <= p or q <= a:
                continue
            if not p <= a < b <= q:
                raise ValueError(f'arcs {arcs[i]} and {arcs[j]} cross')
            h = max(h, top+2)
        done.append((i, h))
    return [h for _, h in sorted(done)]


def book(k, arcs, ruler=None, info=None):
    """Spine point p sits at x = 2p. ruler maps a station to an interval of spine points."""
    high = heights(arcs)
    page = {c: set() for c in PAGES}
    for (p, q, c), h in zip(arcs, high):
        page[c] |= {(x, h) for x in range(2*p, 2*q+1)}
        page[c] |= {(2*e, t) for e in (p, q) for t in range(2, h+1)}
    spine = {(x, 0) for x in range(2*k-1)} | {(2*p, s) for p in range(k) for s in (-1, 1)}
    xy = spine | page['N'] | {(x, -t) for x, t in page['S']}
    xz = spine | page['E'] | {(x, -t) for x, t in page['W']}
    top = {c: max([1]+[t for _, t in page[c]]) for c in PAGES}
    yz = gate(top['S'], top['N'], top['W'], top['E'])
    ruler = {p: (p, p) for p in range(k)} if ruler is None else ruler
    poses = space(xy, xz, yz)
    stations = {}
    for v, (lo, hi) in ruler.items():
        slab = {p for p in poses if 2*lo <= p[0] <= 2*hi}
        stations[v] = frozenset(flood((2*lo, 1, 1), slab))
    return Machine(xy, xz, yz, stations, dict(info or {}, kind='gate', arcs=list(arcs), heights=high, ruler=ruler, points=k))


def direct(n, edges, tries=4000, seed=1):
    """One spine point per vertex. Searches orders and greedy pages, preferring small travel."""
    edges = check(n, edges)
    if any(a == b for a, b in edges):
        return None
    rng, best = random.Random(seed), None
    for _ in range(tries):
        order = list(range(n))
        rng.shuffle(order)
        at = {v: i for i, v in enumerate(order)}
        arcs, used = [None]*len(edges), {c: [] for c in PAGES}
        for i in sorted(range(len(edges)), key=lambda i: (abs(at[edges[i][0]]-at[edges[i][1]]), rng.random())):
            p, q = sorted(at[v] for v in edges[i])
            free = [c for c in PAGES if all(not (p < a < q < b or a < p < b < q) for a, b in used[c])]
            if not free:
                break
            c = rng.choice(free)
            used[c].append((p, q))
            arcs[i] = p, q, c
        else:
            high = heights(arcs)
            top = [max([1]+[h for (_, _, c), h in zip(arcs, high) if c == d]) for d in PAGES]
            size = max(top[0]+top[1], top[2]+top[3]), sum(top)
            if best is None or size < best[0]:
                best = size, arcs, at
    if best is None:
        return None
    _, arcs, at = best
    return book(max(n, 1), arcs, {v: (p, p) for v, p in at.items()})


def route(n, edges):
    """Every finite graph. Blocks of 2m strands joined by mirrored merges, then partners meet."""
    edges = check(n, edges)
    darts = [(v, i, s) for v in range(n) for i, e in enumerate(edges) for s in (0, 1) if e[s] == v]
    size, layers = len(darts), 0
    while 1 << layers < size:
        layers += 1
    row = [2*i+s for _, i, s in darts]           # row[r] is the final rank of the strand at rank r
    arcs, ruler = [], {}

    def place(block, rank):
        return block*size + (rank if block % 2 == 0 else size-1-rank)
    for r, (v, _, _) in enumerate(darts):
        lo, _ = ruler.get(v, (r, r))
        ruler[v] = lo, r
        if r and darts[r-1][0] == v:
            arcs.append((r-1, r, 'E'))
    for i in range(1, layers+1):
        half, pages, new, paint = 1 << (i-1), 'NS' if i % 2 else 'EW', [], {}
        for g in range(0, size, 2*half):
            for c, part in zip(pages, (row[g:g+half], row[g+half:g+2*half])):
                paint.update(dict.fromkeys(part, c))
            new += sorted(row[g:g+2*half])
        rank = {s: r for r, s in enumerate(new)}
        arcs += [(place(i-1, r), place(i, rank[s]), paint[s]) for r, s in enumerate(row)]
        row = new
    for i in range(len(edges)):
        p, q = sorted((place(layers, 2*i), place(layers, 2*i+1)))
        arcs.append((p, q, 'E' if layers % 2 else 'N'))
    k = size*(layers+1) if size else 0
    for v in range(n):
        if v not in ruler:
            ruler[v] = k, k
            k += 1
    return book(k, arcs, ruler, {'layers': layers})


def comb(lanes, flip=False):
    """One of the two fixed strips. With flip the full line is at height 0, otherwise at height 2."""
    top, low = (0, 2) if flip else (2, 0)
    return {(t, top) for t in range(3*lanes-1)} | {(t, 1) for t in range(3*lanes-1) if t % 3 == 1} \
        | {(t, low) for t in range(3*lanes-1) if t % 3 < 2}


def board(columns, rows, notches):
    """Avenues at x = 3c for a low pin, streets at y = 3r for a high pin, a transfer at each notch (c, r)."""
    xy = {(3*c, y) for c in range(columns) for y in range(3*rows-1)}
    xy |= {(x, 3*r) for r in range(rows) for x in range(3*columns-1)}
    xy |= {(3*c+1, 3*r+1) for c, r in notches}
    return xy, comb(columns), comb(rows, True)


def one_maze(n, edges):
    """Station v owns an avenue and a street. Surplus copies and loops get streets of their own."""
    edges = check(n, edges)
    first, extra = {}, []
    for i, (a, b) in enumerate(edges):
        key = min(a, b), max(a, b)
        if a == b or key in first:
            extra.append(i)
        else:
            first[key] = i
    full = bool(extra) or n == 1                 # otherwise the first street and the last avenue are not needed
    columns = [('v', v) for v in range(n if full else n-1)]
    rows = [('v', v) for v in range(1, n)]
    notch = {}
    for v in range(1, n):
        if ('v', v) in columns:
            notch[v, v-1] = ('v', v)
    for (a, b), i in first.items():
        notch[a, b-1] = ('e', i)
    for i in extra:
        a, b = edges[i]
        if a != b:
            notch[a, len(rows)] = notch[b, len(rows)] = ('e', i)
            rows.append(('e', i))
        else:
            notch[a, len(rows)] = notch[a, len(rows)+1] = ('e', i)
            notch[len(columns), len(rows)] = notch[len(columns), len(rows)+1] = ('e', i)
            columns.append(('e', i))
            rows += [('e', i)]*2
    if not rows:
        rows.append(('v', 0))
        notch[0, 0] = ('v', 0)
    xy, xz, yz = board(len(columns), len(rows), notch)
    stations = {v: set() for v in range(n)}
    for p in space(xy, xz, yz):
        c, r = p[0]//3, p[1]//3
        kind, name = (columns[c], notch.get((c, r)), rows[r])[p[2]]
        if kind == 'v':
            stations[name].add(p)
    return Machine(xy, xz, yz, {v: frozenset(s) for v, s in stations.items()},
                   {'kind': 'one', 'columns': columns, 'rows': rows, 'notches': notch})


def houses():
    """Three houses at stations 0, 2, 4, three wells at 1, 3, 5 and a road from every house to every well."""
    return book(6, [(p, p+1, 'N') for p in range(5)]+[(0, 5, 'N'), (0, 3, 'E'), (1, 4, 'W'), (2, 5, 'S')])


def lifts(a, b):
    """a avenues, b streets and a lift at every crossing. Avenue c is station c and street r is station a+r."""
    xs, ys = range(2*a-1), range(2*b-1)
    xy = {(x, y) for x in xs for y in ys if x % 2 == 0 or y % 2 == 0}
    xz = {(x, z) for x in xs for z in range(3) if x % 2 == 0 or z == 2}
    yz = {(y, z) for y in ys for z in range(3) if y % 2 == 0 or z == 0}
    stations = {c: frozenset((2*c, y, 0) for y in ys) for c in range(a)}
    stations.update({a+r: frozenset((x, 2*r, 2) for x in xs) for r in range(b)})
    return Machine(xy, xz, yz, stations, {'kind': 'lifts'})


LONG = """##...#.#.##  ...#.###...  ####.#...#.  .#.#.#.#.#.  ...........  #..#..###.#  ..#..###..#  #...#.#..##  ##.##...##.
          #...#....#.  #.#...##...  ..###.#.###  .#.#.#.....  ...........  .#.#.#.#...  ...#.#...#.  .###..###..  ###.#.....#"""


def long_cube():
    """A cube with the same gate found by computer search. The stations are only the start 0 and the goal 1."""
    xy, xz = ({(x, 4-i) for i, row in enumerate(line.split()) for x, c in enumerate(row) if c == '.'} for line in LONG.splitlines())
    return Machine(xy, xz, gate(4, 4, 4, 4), {0: frozenset({(5, -3, 0)}), 1: frozenset({(10, 0, 4)})}, {'kind': 'long'})


def check(n, edges):
    edges = [tuple(e) for e in edges]
    if n < 1 or any(len(e) != 2 or not all(type(v) is int and 0 <= v < n for v in e) for e in edges):
        raise ValueError('vertices are 0..n-1 and an edge is a pair of them')
    return edges


def space(xy, xz, yz):
    """All legal poses."""
    at_x, at_y = {}, {}
    for x, z in xz:
        at_x.setdefault(x, set()).add(z)
    for y, z in yz:
        at_y.setdefault(y, set()).add(z)
    return {(x, y, z) for x, y in xy for z in at_x.get(x, ()) if z in at_y.get(y, ())}


def steps(pose):
    for i in range(3):
        for d in (-1, 1):
            yield pose[:i]+(pose[i]+d,)+pose[i+1:]


def flood(start, allowed):
    seen, todo = {start}, [start]
    while todo:
        for q in steps(todo.pop()):
            if q in allowed and q not in seen:
                seen.add(q)
                todo.append(q)
    return seen


def travel(machine):
    """Positions minus one on each axis."""
    x = [a for a, _ in machine.xy | machine.xz]
    y = [b for _, b in machine.xy] + [a for a, _ in machine.yz]
    z = [b for _, b in machine.xz | machine.yz]
    return tuple(max(t)-min(t) for t in (x, y, z))


def solve(machine, start, goal):
    """A shortest list of slides such as ('x', 4) and the number of shortest lists. One slide moves one bar any distance."""
    poses = space(machine.xy, machine.xz, machine.yz)
    goals = {goal} if isinstance(goal, tuple) else set(goal)
    far, ways, last, todo = {start: 0}, {start: 1}, {}, deque([start])
    while todo:
        p = todo.popleft()
        for i in range(3):
            for d in (-1, 1):
                q = p[:i]+(p[i]+d,)+p[i+1:]
                while q in poses:
                    if q not in far:
                        far[q], ways[q], last[q] = far[p]+1, 0, (p, ('xyz'[i], q[i]-p[i]))
                        todo.append(q)
                    if far[q] == far[p]+1:
                        ways[q] += ways[p]
                    q = q[:i]+(q[i]+d,)+q[i+1:]
    ends = [q for q in goals if q in far]
    if not ends:
        return None
    best = min(far[q] for q in ends)
    ends = sorted(q for q in ends if far[q] == best)
    q, path = ends[0], []
    while q != start:
        q, move = last[q]
        path.append(move)
    return path[::-1], sum(ways[q] for q in ends)


def render(machine):
    """Three faces as text. A dot is open, # is solid. First axis to the right, second axis up."""
    out = []
    for name, face in (('xy', machine.xy), ('xz', machine.xz), ('yz', machine.yz)):
        xs, ys = [a for a, _ in face], [b for _, b in face]
        out.append(f'{name[1]} up, {name[0]} to the right')
        for b in range(max(ys), min(ys)-1, -1):
            out.append(f'{b:4d}  '+' '.join('.' if (a, b) in face else '#' for a in range(min(xs), max(xs)+1)))
        out.append('      '+' '.join(str(abs(a) % 10) for a in range(min(xs), max(xs)+1)))
        out.append('')
    return '\n'.join(out)


def planar(links):
    """Strong Hanani-Tutte theorem. Put the vertices on a line and draw all edges above it. The graph is planar exactly
    when sliding edges over vertices can make every two disjoint edges cross evenly, which is linear algebra mod 2."""
    near = {}
    for a, b in links:
        if a != b:
            near.setdefault(a, set()).add(b)
            near.setdefault(b, set()).add(a)
    small = [v for v in near if len(near[v]) < 3]
    while small:                                    # drop leaves and smooth vertices of degree two
        v = small.pop()
        if v in near and len(near[v]) < 3:
            ends = near.pop(v)
            for a in ends:
                near[a].discard(v)
                near[a] |= ends-{a}
            small += ends
    at = {v: i for i, v in enumerate(near)}
    edges = [(at[a], at[b]) for a in near for b in near[a] if at[a] < at[b]]
    n, pivots = len(near), {}
    for i, j in combinations(range(len(edges)), 2):
        (a, b), (c, d) = edges[i], edges[j]
        if len({a, b, c, d}) < 4:
            continue
        row = 1 << 1+i*n+c | 1 << 1+i*n+d | 1 << 1+j*n+a | 1 << 1+j*n+b | (a < c < b < d or c < a < d < b)
        while row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row == 1:
            return False
        if row:
            pivots[row.bit_length()] = row
    return True


def main(words):
    kind = next((w for w in words if w.startswith('--')), '--one')
    words = [w for w in words if not w.startswith('--')]
    if words:
        n, edges = int(words[0]), [(int(w[0]), int(w[1])) for w in words[1:]]
        machine = {'--one': one_maze, '--gate': direct, '--route': route}[kind](n, edges)
        if machine is None:
            sys.exit('no drawing with one spine point per vertex was found, use --route')
        start, goal = min(machine.stations[0]), machine.stations[n-1]
    else:
        machine, start, goal = {'--lifts': (lifts(3, 3), (0, 0, 0), (4, 4, 0)), '--long': (long_cube(), (5, -3, 0), (10, 0, 4))}.get(
            kind, (houses(), (8, 0, -3), (10, -3, 0)))
    print(render(machine))
    print('travel', *travel(machine), ' poses', len(space(machine.xy, machine.xz, machine.yz)))
    answer = solve(machine, start, goal)
    print('from', start, 'to', goal if isinstance(goal, tuple) else 'the last station')
    print('no solution' if answer is None else f'{len(answer[0])} slides, {answer[1]} shortest: '+' '.join(f'{a}{d:+d}' for a, d in answer[0]))


if __name__ == '__main__':
    main(sys.argv[1:])
