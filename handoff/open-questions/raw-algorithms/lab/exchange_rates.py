"""Finite checks for research/universal/exchange_rates.md.

A puzzle is a dictionary that lists for every position the positions one move away. A box of
buttons is a list of lists: box[b][x] is where a press of button b leads from position x. Run
this file for a report. The functions are used by test_exchange_rates.py.
"""
from fractions import Fraction
from itertools import combinations, product
from math import gcd
import random


def reversible(graph):
    return all(p in graph[q] for p in graph for q in graph[p])


def width(graph):
    return max(len(graph[p]) for p in graph)


def fair(box, read, graph, two_way=False):
    """Every press is a move of the puzzle and every move is one press away, from every position
    of the box. Every button is a permutation, and every position of the puzzle is shown."""
    size = len(read)
    if set(read) != set(graph):
        return False
    backs = []
    for f in box:
        if sorted(f) != list(range(size)):
            return False
        back = [0] * size
        for x, y in enumerate(f):
            back[y] = x
        backs.append(back)
    for x in range(size):
        seen = [read[f[x]] for f in box]
        if two_way:
            seen += [read[f[x]] for f in backs]
        if set(seen) != set(graph[read[x]]):
            return False
    return True


# One position of the box for each move of the puzzle.

def walker(graph):
    """Button b: go out by door number b, counted from the door you came in by."""
    arcs = [(p, q) for p in graph for q in graph[p]]
    number = {a: i for i, a in enumerate(arcs)}
    box = []
    for b in range(width(graph)):
        press = []
        for p, q in arcs:
            doors = graph[p]
            out = doors[(doors.index(q) + b) % len(doors)]
            press.append(number[out, p])
        box.append(press)
    return box, [p for p, _ in arcs]


def thick(graph, k):
    """k copies of every move, spread so that each of the deg(p) copies of a position p has k ends
    and sees every neighbour. Returns the copies and the edges between them."""
    start, copies = {}, []
    for p in graph:
        start[p] = len(copies)
        copies += [p] * len(graph[p])
    edges = []
    for p in graph:
        for q in graph[p]:
            if p < q:
                for c in range(k):
                    i, j = graph[p].index(q), graph[q].index(p)
                    edges.append((start[p] + (i + c) % len(graph[p]),
                                  start[q] + (j + c) % len(graph[q])))
    return copies, edges


def matchings(size, arcs, k):
    """Split a k-regular list of arcs (x, y), x on the left and y on the right, into k
    permutations. This is the theorem of König."""
    left = [[] for _ in range(size)]
    for x, y in arcs:
        left[x].append(y)
    result = []
    for _ in range(k):
        match = [None] * size

        def find(x, seen):
            for y in left[x]:
                if y not in seen:
                    seen.add(y)
                    if match[y] is None or find(match[y], seen):
                        match[y] = x
                        return True
            return False

        for x in range(size):
            if not find(x, set()):
                raise ValueError("not regular")
        press = [0] * size
        for y, x in enumerate(match):
            press[x] = y
            left[x].remove(y)
        result.append(press)
    return result


def knobs(graph):
    """Half as many buttons when each may be pressed forward or backward. Theorem of Petersen."""
    k = (width(graph) + 1) // 2
    copies, edges = thick(graph, 2 * k)
    at = [[] for _ in copies]
    for e, (x, y) in enumerate(edges):
        at[x].append((e, y))
        at[y].append((e, x))
    used, arcs = set(), []
    for s in range(len(copies)):
        x = s
        while at[x]:
            e, y = at[x].pop()
            if e not in used:
                used.add(e)
                arcs.append((x, y))
                x = y
    return matchings(len(copies), arcs, k), copies


def own_undo(graph):
    """As many buttons as the greatest number of moves, each its own undo, on twice the moves."""
    k = width(graph)
    copies, edges = thick(graph, k)
    size = len(copies)
    arcs = edges + [(y, x) for x, y in edges]
    box = []
    for f in matchings(size, arcs, k):
        back = [0] * size
        for x, y in enumerate(f):
            back[y] = x
        box.append([size + y for y in f] + back)
    return box, copies + copies


# One-way moves.

def strongly_connected(graph):
    def reach(g):
        seen, todo = {next(iter(g))}, [next(iter(g))]
        while todo:
            for q in g[todo.pop()]:
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
        return len(seen) == len(g)
    back = {p: [q for q in graph if p in graph[q]] for p in graph}
    return reach(graph) and reach(back)


def weights(graph, k):
    """The least positive whole numbers w with k w(q) = sum of w(p) over the presses p -> q, when
    a position with fewer than k moves repeats its last move."""
    names = list(graph)
    n = len(names)
    table = [[0] * n for _ in names]
    for i, p in enumerate(names):
        doors = [graph[p][min(b, len(graph[p]) - 1)] for b in range(k)]
        for q in doors:
            table[i][names.index(q)] += 1
    rows = [[Fraction(table[i][j] - (k if i == j else 0)) for i in range(n)] for j in range(n)]
    rows[-1] = [Fraction(1)] * n
    right = [Fraction(0)] * (n - 1) + [Fraction(1)]
    for c in range(n):
        r = next(r for r in range(c, n) if rows[r][c] != 0)
        rows[c], rows[r] = rows[r], rows[c]
        right[c], right[r] = right[r], right[c]
        scale = rows[c][c]
        rows[c] = [v / scale for v in rows[c]]
        right[c] /= scale
        for r in range(n):
            if r != c and rows[r][c] != 0:
                f = rows[r][c]
                rows[r] = [a - f * b for a, b in zip(rows[r], rows[c])]
                right[r] -= f * right[c]
    common = 1
    for v in right:
        common = common * v.denominator // gcd(common, v.denominator)
    whole = [int(v * common) for v in right]
    d = 0
    for v in whole:
        d = gcd(d, v)
    return {p: v // d for p, v in zip(names, whole)}


def undoable(graph, k=None):
    """A strongly connected puzzle, one-way moves allowed, as k buttons that can be undone."""
    k = k or width(graph)
    w = weights(graph, k)
    start, copies = {}, []
    for p in graph:
        start[p] = len(copies)
        copies += [p] * w[p]
    filled, arcs = {p: 0 for p in graph}, []
    for x, p in enumerate(copies):
        for b in range(k):
            q = graph[p][min(b, len(graph[p]) - 1)]
            arcs.append((x, start[q] + filled[q] // k))
            filled[q] += 1
    return matchings(len(copies), arcs, k), copies


def ladder(n):
    """Climb one rung or drop to the floor. At the top a climb stays at the top."""
    return {i: sorted({0, min(i + 1, n)}) for i in range(n + 1)}


def ring_of_discs(n):
    """Turn a ring of n two-faced discs by one place, with or without a flip at the gate."""
    size = 2 ** n
    box = [[((x << 1) | ((x >> (n - 1)) ^ b)) & (size - 1) for x in range(size)] for b in (0, 1)]
    read = []
    for x in range(size):
        run = 0
        while run < n and x >> run & 1:
            run += 1
        read.append(run)
    return box, read


def least_box(graph, k, limit):
    """The least number of positions of a box of k undoable buttons, every press a move. Complete
    search over readings and permutations, for very small cases only."""
    from itertools import permutations
    names = list(graph)
    for size in range(len(names), limit + 1):
        for cuts in combinations(range(1, size), len(names) - 1):
            ends = (0,) + cuts + (size,)
            read = [p for p, a, b in zip(names, ends, ends[1:]) for _ in range(b - a)]
            good = [f for f in permutations(range(size))
                    if all(read[f[x]] in graph[read[x]] for x in range(size))]
            for box in combinations(good, k):
                if fair(box, read, graph):
                    return size
            for f in good:
                if fair([f] * k, read, graph):
                    return size
    return None


# The law of parts, places and rules.

def machine(graph, w):
    """Two-place pieces and rules on at most w pieces that play a reversible puzzle. Returns the
    pieces, the rules as lists of (piece, value) that may not all hold, the long demands as lists
    of pieces of which one is on, and the reading."""
    names = list(graph)
    n = len(names)
    h = w // 2
    q = 1
    while q ** w < n * n:
        q += 1
    small = 1
    if w % 2:
        while small * small < q:
            small += 1
    sizes = [q] * h + ([small] if w % 2 else [])

    def digits(i):
        out = []
        for s in sizes:
            out.append(i % s)
            i //= s
        return out
    code = {p: digits(i) for i, p in enumerate(names)}
    decode = {tuple(d): p for p, d in code.items()}
    pieces, rules, demands = [], [], []
    for side in "uv":
        for r, s in enumerate(sizes):
            cells = [(side, r, a) for a in range(s)]
            pieces += cells
            rules += [[(a, 1), (b, 1)] for a, b in combinations(cells, 2)]
            demands.append([("free", side)] + cells)
    pieces += [("free", "u"), ("free", "v")]
    rules.append([(("free", "u"), 1), (("free", "v"), 1)])
    if w % 2:
        cells = [("pair", a, b) for a in range(small) for b in range(small)]
        pieces += cells
        rules += [[(a, 1), (b, 1)] for a, b in combinations(cells, 2)]
        for _, a, b in cells:
            rules.append([(("pair", a, b), 1), (("u", h, a), 0)])
            rules.append([(("pair", a, b), 1), (("v", h, b), 0)])
        demands.append([("free", "u"), ("free", "v")] + cells)
    for du in product(*map(range, sizes)):
        for dv in product(*map(range, sizes)):
            p, r = decode.get(du), decode.get(dv)
            if p is not None and r is not None and (p == r or r in graph[p]):
                continue
            rule = [(("u", i, du[i]), 1) for i in range(h)] + [(("v", i, dv[i]), 1) for i in range(h)]
            if w % 2:
                rule.append((("pair", du[h], dv[h]), 1))
            rules.append(rule)

    def read(state):
        side = "v" if state[("free", "u")] else "u"
        d = tuple(next(a for a in range(s) if state[(side, r, a)]) for r, s in enumerate(sizes))
        return decode[d]
    return pieces, rules, demands, read


def split(pieces, demands):
    """Cut every demand with more than three pieces into demands on three, with new pieces."""
    pieces, rules = list(pieces), []
    for t, d in enumerate(demands):
        if len(d) <= 3:
            rules.append([(z, 0) for z in d])
            continue
        links = [("link", t, j) for j in range(len(d) - 3)]
        pieces += links
        rules.append([(d[0], 0), (d[1], 0), (links[0], 0)])
        for j in range(1, len(links)):
            rules.append([(links[j - 1], 1), (d[j + 1], 0), (links[j], 0)])
        rules.append([(links[-1], 1), (d[-2], 0), (d[-1], 0)])
    return pieces, rules


def plays(graph, w, short):
    """Explore the whole machine. True if every play with k changes of the reading is a solution
    with k moves and the other way round, from every state."""
    pieces, rules, demands, read = machine(graph, w)
    if short:
        pieces, more = split(pieces, demands)
        rules = rules + more
    else:
        rules = rules + [[(z, 0) for z in d] for d in demands]
    assert not short or max(map(len, rules)) <= w
    place = {z: i for i, z in enumerate(pieces)}
    touching = [[] for _ in pieces]
    for rule in rules:
        coded = [(place[z], v) for z, v in rule]
        for i, v in coded:
            touching[i].append((v, [c for c in coded if c[0] != i]))

    def state_of(x):
        return {z: x >> i & 1 for z, i in place.items()}

    def steps(x):
        for i in range(len(pieces)):
            v = 1 - (x >> i & 1)
            if all(v != a or any((x >> j & 1) != b for j, b in rest) for a, rest in touching[i]):
                yield x ^ (1 << i)
    first = next(iter(graph))
    legal = None
    h, n = w // 2, len(graph)
    start = {z: 0 for z in pieces}
    q = 1 + max(z[2] for z in pieces if z[0] == "u" and z[1] == 0)
    for r in range(len({z[1] for z in pieces if z[0] == "u"})):
        start[("u", r, 0)] = 1
    start[("free", "v")] = 1
    for t, d in enumerate(demands):
        on = next((i for i, z in enumerate(d) if start[z]), None)
        assert on is not None
        for z in pieces:
            if z[0] == "link" and z[1] == t and z[2] < on - 1:
                start[z] = 1
    x0 = sum(start[z] << i for z, i in place.items())
    for rule in rules:
        assert not all((x0 >> place[z] & 1) == v for z, v in rule)
    seen, todo = {x0: read(state_of(x0))}, [x0]
    assert seen[x0] == first
    parent = {}

    def root(x):
        while parent.get(x, x) != x:
            parent[x] = parent.get(parent[x], parent[x])
            x = parent[x]
        return x
    exits = set()
    while todo:
        x = todo.pop()
        for y in steps(x):
            if y not in seen:
                seen[y] = read(state_of(y))
                todo.append(y)
            if seen[x] == seen[y]:
                parent[root(x)] = root(y)
            else:
                exits.add((seen[x], seen[y]))
    rooms = {}
    for x, p in seen.items():
        rooms.setdefault(p, set()).add(root(x))
    return (exits == {(p, r) for p in graph for r in graph[p]}
            and all(len(v) == 1 for v in rooms.values()), len(pieces), len(seen))


# Free switches: every setting is allowed and every flip has to be a move.

def free_switches(graph, k):
    """A reading of k free two-place switches that is fairly the puzzle, or None. Complete search."""
    size = 1 << k
    value = [None] * size
    order = sorted(range(size), key=lambda x: (bin(x).count("1"), x))

    def good(x):
        seen, unknown = set(), 0
        for i in range(k):
            v = value[x ^ (1 << i)]
            if v is None:
                unknown += 1
            elif v not in graph[value[x]]:
                return False
            else:
                seen.add(v)
        return len(graph[value[x]]) - len(seen) <= unknown

    def go(t):
        if t == size:
            return True
        x = order[t]
        for p in graph:
            value[x] = p
            if good(x) and all(value[x ^ (1 << i)] is None or good(x ^ (1 << i))
                               for i in range(k)) and go(t + 1):
                return True
        value[x] = None
        return False
    return value if go(0) else None


def ring(n):
    return {i: sorted({(i + 1) % n, (i - 1) % n}) for i in range(n)}


def star(m):
    return {0: list(range(1, m + 1)), **{i: [0] for i in range(1, m + 1)}}


def path(n):
    return {i: [j for j in (i - 1, i + 1) if 0 <= j < n] for i in range(n)}


def door_switches(graph, start):
    """One two-place switch for every move of a reversible puzzle and its undoing. A setting is
    legal if at most one room besides the start has an odd number of flipped doors. Returns the
    legal settings with their readings and checks that flips are moves and moves are flips."""
    doors = [(p, q) for p in graph for q in graph[p] if p < q]
    legal = {}
    for x in range(1 << len(doors)):
        odd = set()
        for i, (p, q) in enumerate(doors):
            if x >> i & 1:
                odd ^= {p, q}
        odd -= {start}
        if len(odd) <= 1:
            legal[x] = odd.pop() if odd else start
    good = all(sorted(legal[x ^ (1 << i)] for i in range(len(doors)) if x ^ (1 << i) in legal)
               == sorted(graph[p]) for x, p in legal.items())
    return legal, good


def two_dials(children, root=0):
    """A map for two free dials that plays a tree: every room is a rectangle with its children as
    islands inside. Returns the table of rooms."""
    def draw(v):
        parts = [draw(c) for c in children.get(v, [])]
        if not parts:
            return [[v]]
        high = max(len(t) for t in parts)
        rows = [[v] for _ in range(high + 2)]
        for t in parts:
            for i, row in enumerate(rows):
                row += (t[i - 1] if 1 <= i <= len(t) else [v] * len(t[0])) + [v]
        return rows
    table = draw(root)
    return [[root] * (len(table[0]) + 2)] + [[root] + r + [root] for r in table] + \
        [[root] * (len(table[0]) + 2)]


def ring_map(trees):
    """A map for two free dials that plays a ring of three or more rooms with trees attached. Each
    entry is a pair (room of the ring, children of every room of its tree)."""
    tables = [two_dials(children, room) for room, children in trees]
    high = max(map(len, tables))
    rows = [[] for _ in range(high)]
    for (room, _), table in zip(trees, tables):
        for i in range(high):
            rows[i] += table[i] if i < len(table) else [room] * len(table[0])
    return rows


def map_plays(table, graph):
    """Two free dials under this map are the puzzle with unseen steps: every room is one piece, and
    rooms touch exactly when a move joins them."""
    h, w = len(table), len(table[0])
    seen, touching, pieces = set(), set(), {}
    for cell in product(range(h), range(w)):
        for d in ((0, 1), (1, 0)):
            a = table[cell[0]][cell[1]]
            b = table[(cell[0] + d[0]) % h][(cell[1] + d[1]) % w]
            if a != b:
                touching |= {(a, b), (b, a)}
        if cell not in seen:
            a = table[cell[0]][cell[1]]
            pieces[a] = pieces.get(a, 0) + 1
            seen.add(cell)
            todo = [cell]
            while todo:
                i, j = todo.pop()
                for c in (((i + 1) % h, j), ((i - 1) % h, j), (i, (j + 1) % w), (i, (j - 1) % w)):
                    if c not in seen and table[c[0]][c[1]] == a:
                        seen.add(c)
                        todo.append(c)
    return touching == {(p, q) for p in graph for q in graph[p]} and \
        pieces == {p: 1 for p in graph}


# Tilting, pegs.

def tilt(board, marbles, d):
    """All marbles slide as far as they can. Board is a set of open cells."""
    dx, dy = d
    order = sorted(range(len(marbles)), key=lambda i: -(marbles[i][0] * dx + marbles[i][1] * dy))
    place = list(marbles)
    for i in order:
        x, y = place[i]
        while (x + dx, y + dy) in board and (x + dx, y + dy) not in place:
            x, y = x + dx, y + dy
            place[i] = (x, y)
    return tuple(place)


def peg_tree(children):
    """A walker peg at the root and one peg for every branch. Jump along parent, branch, child."""
    nodes = [0]
    for p in nodes:
        nodes += children.get(p, [])
    lines = [(p, (p, c), c) for p in children for c in children[p]]
    start = frozenset([0] + [(p, c) for p, _, c in lines])
    found, todo = {start: {0}}, [start]
    ok = True
    while todo:
        s = todo.pop()
        walkers = [v for v in nodes if v in s]
        ok &= len(walkers) == 1
        nexts = []
        for a, m, b in lines + [(b, m, a) for a, m, b in lines]:
            if a in s and m in s and b not in s:
                t = s - {a, m} | {b}
                nexts.append(b)
                if t not in found:
                    found[t] = b
                    todo.append(t)
        ok &= sorted(nexts) == sorted(children.get(walkers[0], []))
    return ok and len(found) == len(nodes)


def random_graph(n, rng, extra):
    graph = {p: set() for p in range(n)}
    for p in range(1, n):
        q = rng.randrange(p)
        graph[p].add(q)
        graph[q].add(p)
    for _ in range(extra):
        p, q = rng.sample(range(n), 2)
        graph[p].add(q)
        graph[q].add(p)
    return {p: sorted(s) for p, s in graph.items()}


def random_digraph(n, k, rng):
    while True:
        graph = {p: sorted(rng.sample(range(n), rng.randint(1, min(k, n)))) for p in range(n)}
        if strongly_connected(graph):
            return graph


if __name__ == "__main__":
    rng = random.Random(1)
    for n in range(2, 9):
        for _ in range(40):
            g = random_graph(n, rng, rng.randrange(6))
            m = sum(map(len, g.values()))
            box, read = walker(g)
            assert fair(box, read, g) and len(read) == m and len(box) == width(g)
            box, read = knobs(g)
            assert fair(box, read, g, True) and len(read) == m and len(box) == (width(g) + 1) // 2
            box, read = own_undo(g)
            assert fair(box, read, g) and all(f[f[x]] == x for f in box for x in range(len(f)))
    print("reversible puzzles: three kinds of buttons on random graphs up to 8 positions")
    for n in range(1, 11):
        box, read = ring_of_discs(n)
        assert fair(box, read, ladder(n)) and sum(weights(ladder(n), 2).values()) == 2 ** n
    print("ring of discs is the ladder for 1 to 10 rungs, weight 2^n")
    worst = {}
    for n in range(2, 7):
        for _ in range(300):
            g = random_digraph(n, 2, rng)
            if width(g) < 2:
                continue
            box, read = undoable(g, 2)
            assert fair(box, read, g)
            worst[n] = max(worst.get(n, 0), len(read))
            assert len(read) <= n * 2 ** (n - 1)
    print("one-way puzzles with two undoable buttons, largest box seen:", worst)
    for w in (3, 4, 5):
        g = random_graph(6, rng, 3)
        print("machine with rules on", w, "pieces:", plays(g, w, False))
    print("with rules cut to three:", plays(random_graph(4, rng, 1), 3, True))
