"""Print the fingerprint of a puzzle and find puzzles that are secretly the same.

A puzzle is a start, a goal test and a list of moves. Each move has a name and
says which piece moves. An explicit graph works too. The fingerprint holds only
facts about the puzzle itself and none about how it is built, so two puzzles made of
different parts can be compared. See research/universal/raw_type_census.md.

  python -B lab/raw_types.py                    fingerprint the whole sample
  python -B lab/raw_types.py "Chinese rings 4"  one puzzle, all features
  python -B lab/raw_types.py --same             every pair that is the same puzzle
  python -B lab/raw_types.py --graph file.json  {"start":0,"goal":[3],"edges":[[0,1],...]}
  python -B lab/raw_types.py --csv out.csv      write the table

Words used below. A position is everything that can change. A move leads from one
position to another. A puzzle is reversible if every move can be undone at once.
A dead end is a position from which the goal cannot be reached any more.
"""

import argparse
import csv
import hashlib
import json
import math
import sys
from collections import Counter, defaultdict, deque
from itertools import combinations


class Puzzle:
    """start: any hashable. goal: a test or a set. moves(s) yields
    (name, piece, next) or (name, piece, next, label of that piece afterwards).
    misplaced(s) counts pieces out of place and is zero exactly at the goal."""

    def __init__(self, name, family, start, goal, moves, misplaced=None, buttons=False,
                 perms=None, known=None, note="", limit=200000):
        self.name, self.family, self.start = name, family, start
        self.goal = goal if callable(goal) else set(goal).__contains__
        self.moves, self.misplaced, self.buttons = moves, misplaced, buttons
        self.perms, self.known, self.note, self.limit = perms, known, note, limit

    @classmethod
    def from_graph(cls, name, start, goal, edges, family="graph", two_way=False, **more):
        """Edges are (from, to) or (from, to, piece) or (from, to, piece, name)."""
        out = defaultdict(list)
        for e in edges:
            a, b, piece, label = (tuple(e) + (0, None)[len(e) - 2:] if len(e) < 4 else tuple(e))
            out[a].append((label if label is not None else (piece, b), piece, b))
            if two_way:
                out[b].append((label if label is not None else (piece, a), piece, a))
        return cls(name, family, start, goal, lambda s: out[s], **more)


class Graph:
    """All positions that can be reached from the start, numbered in the order found."""

    def __init__(self, puzzle):
        number, states, arcs = {puzzle.start: 0}, [puzzle.start], []
        pieces, names = {}, {}
        for s in states:
            row = []
            for move in puzzle.moves(s):
                name, piece, to = move[:3]
                after = move[3] if len(move) > 3 else piece
                if to == s:
                    continue
                if to not in number:
                    if len(states) >= puzzle.limit:
                        raise ValueError(f"{puzzle.name}: more than {puzzle.limit} positions")
                    number[to] = len(states)
                    states.append(to)
                row.append((number[to], names.setdefault(name, len(names)),
                            pieces.setdefault(piece, len(pieces)),
                            pieces.setdefault(after, len(pieces))))
            arcs.append(row)
        self.puzzle, self.states, self.arcs = puzzle, states, arcs
        self.n = len(states)
        self.names = len(names)
        self.out = [sorted({a[0] for a in row}) for row in arcs]
        self.goal = [bool(puzzle.goal(s)) for s in states]
        self.into = [[] for _ in states]
        for p, row in enumerate(self.out):
            for q in row:
                self.into[q].append(p)
        self.size = sum(map(len, self.out))
        sets = [set(row) for row in self.out]
        self.reversible = all(p in sets[q] for p, row in enumerate(self.out) for q in row)
        self.near = [sorted(set(a) | set(b)) for a, b in zip(self.out, self.into)]


def spread(near, sources):
    """Breadth-first distances from a list of positions, None where unreachable."""
    d = [None] * len(near)
    queue = deque()
    for s in sources:
        d[s] = 0
        queue.append(s)
    while queue:
        p = queue.popleft()
        for q in near[p]:
            if d[q] is None:
                d[q] = d[p] + 1
                queue.append(q)
    return d


# ---- Smallest forms -------------------------------------------------------

def refine(out, colour, counted=False):
    """The coarsest partition that refines the colouring and in which positions of one
    block have moves into the same blocks (counted: equally many into each). The block
    numbers depend on the shape alone, so they give a canonical order."""
    n = len(out)
    rank = {c: i for i, c in enumerate(sorted(set(colour)))}
    now = [rank[c] for c in colour]
    blocks = len(rank)
    while True:
        if counted:
            sig = [(now[p], tuple(sorted([now[q] for q in out[p]]))) for p in range(n)]
        else:
            sig = [(now[p], tuple(sorted({now[q] for q in out[p]}))) for p in range(n)]
        rank = {c: i for i, c in enumerate(sorted(set(sig)))}
        now = [rank[c] for c in sig]
        if len(rank) == blocks:
            return now, blocks
        blocks = len(rank)


def digest(x):
    return hashlib.sha256(repr(x).encode()).hexdigest()[:12]


def fair_form(g, counted=False):
    """Smallest fair form. Returns (start block, goal blocks, moves of each block)."""
    block, k = refine(g.out, [int(b) for b in g.goal], counted)
    rows, goal = [None] * k, [False] * k
    for p in range(g.n):
        b = block[p]
        if rows[b] is None:
            to = [block[q] for q in g.out[p]]
            rows[b] = tuple(sorted(to)) if counted else tuple(sorted(set(to)))
            goal[b] = g.goal[p]
    return block[0], tuple(i for i in range(k) if goal[i]), tuple(rows)


def components(out):
    """Strongly connected components, each one listed after all those it can reach."""
    n = len(out)
    index, low, comp = [None] * n, [0] * n, [None] * n
    stack, groups, clock = [], [], 0
    for root in range(n):
        if index[root] is not None:
            continue
        work = [(root, 0)]
        while work:
            p, i = work.pop()
            if i == 0:
                index[p] = low[p] = clock
                clock += 1
                stack.append(p)
            for j in range(i, len(out[p])):
                q = out[p][j]
                if index[q] is None:
                    work.append((p, j + 1))
                    work.append((q, 0))
                    break
                if comp[q] is None:
                    low[p] = min(low[p], index[q])
            else:
                if low[p] == index[p]:
                    group = []
                    while True:
                        q = stack.pop()
                        comp[q] = len(groups)
                        group.append(q)
                        if q == p:
                            break
                    groups.append(group)
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[p])
    return comp, groups


def stretched_form(g):
    """Weak bisimulation in which only the goal is seen and every move is free."""
    comp, groups = components(g.out)
    down = [sorted({comp[q] for p in group for q in g.out[p]} - {i}) for i, group in enumerate(groups)]
    kinds = [sorted({g.goal[p] for p in group}) for group in groups]
    block = {(i, k): int(k) for i, ks in enumerate(kinds) for k in ks}
    count = len(set(block.values()))
    while True:
        reach = []
        for i, ks in enumerate(kinds):
            m = 0
            for k in ks:
                m |= 1 << block[i, k]
            for j in down[i]:
                m |= reach[j]
            reach.append(m)
        sig = {u: (block[u], reach[u[0]]) for u in block}
        rank = {c: i for i, c in enumerate(sorted(set(sig.values())))}
        block = {u: rank[c] for u, c in sig.items()}
        if len(rank) == count:
            break
        count = len(rank)
    rows = {}
    for (i, k), b in block.items():
        rows[b] = (k, tuple(x for x in range(count) if reach[i] >> x & 1))
    return block[comp[0], g.goal[0]], tuple(rows[b] for b in range(count))


def stretched_number(g):
    """The one number that decides everything under stretching when a solved puzzle stays
    solved. 0 is solved. Otherwise it is one more than the least number that no position
    within reach has: 1 is lost, 2 cannot be lost, 3 can be lost at every moment until it
    is solved, 4 can be lost but also be brought where it cannot."""
    out = [[] if g.goal[p] else g.out[p] for p in range(g.n)]
    comp, groups = components(out)
    sees, number = [], []
    for i, group in enumerate(groups):
        below = set()
        for j in {comp[q] for p in group for q in out[p]} - {i}:
            below |= sees[j]
        k = 0 if g.goal[group[0]] else 1 + next(m for m in range(len(below) + 1) if m not in below)
        number.append(k)
        sees.append(below | {k})
    return number[comp[0]]


def shape(form):
    """What is left of a smallest fair form after blind alleys are cut off and every
    straight corridor is shortened to one step. Returns labels and typed edges."""
    start, goals, rows = form
    marked = {start, *goals}
    out = {b: set(r) for b, r in enumerate(rows)}
    into = {b: set() for b in out}
    for b, r in out.items():
        for q in r:
            into[q].add(b)
    todo = list(out)
    while todo:
        b = todo.pop()
        if b in out and b not in marked and len(out[b]) == 1 and out[b] == into[b] and b not in out[b]:
            a = next(iter(out[b]))
            out[a].discard(b)
            into[a].discard(b)
            del out[b], into[b]
            todo.append(a)

    def passes(b):
        if b in marked or b in out[b]:
            return None
        if out[b] == into[b] and len(out[b]) == 2:
            return 2
        if len(out[b]) == len(into[b]) == 1 and out[b] != into[b]:
            return 1
        return None
    keep = [b for b in out if passes(b) is None]
    edges = []
    for a in keep:
        for b in out[a]:
            way, prev, at = 2 if a in out[b] else 1, a, b
            while passes(at):
                nxt = next(q for q in out[at] if q != prev)
                prev, at = at, nxt
            edges.append((a, at, way))
    if not keep:
        return [], []
    at = {b: i for i, b in enumerate(keep)}
    label = [(b == start, b in goals) for b in keep]
    return label, sorted((at[a], at[b], w) for a, b, w in edges)


# ---- Exact copies ---------------------------------------------------------

def paint(n, out, into, colour):
    """Colour refinement along moves in both directions, canonical numbering."""
    blocks = -1
    while True:
        rank = {c: i for i, c in enumerate(sorted(set(colour)))}
        colour = [rank[c] for c in colour]
        if len(rank) == blocks:
            return colour
        blocks = len(rank)
        colour = [(colour[p], tuple(sorted((w, colour[q]) for q, w in out[p])),
                   tuple(sorted((w, colour[q]) for q, w in into[p]))) for p in range(n)]


def typed(n, edges):
    out, into = [[] for _ in range(n)], [[] for _ in range(n)]
    for a, b, w in edges:
        out[a].append((b, w))
        into[b].append((a, w))
    return out, into


def same_graph(one, two, budget=4000):
    """Is there a relabelling that carries one marked graph to the other? Each graph is
    (labels, [(from, to, type), ...]). Returns the map, None, or 'unknown'."""
    (la, ea), (lb, eb) = one, two
    n = len(la)
    if n != len(lb) or len(ea) != len(eb):
        return None
    if Counter(la) != Counter(lb):
        return None
    oa, ia = typed(n, ea)
    ob, ib = typed(n, eb)
    goal = Counter(eb)
    left = [budget]
    rank = {c: i for i, c in enumerate(sorted(set(la)))}

    def search(ca, cb):
        left[0] -= 1
        if left[0] < 0:
            return "unknown"
        # Refine both at once so that colours mean the same on both sides.
        both = paint(2 * n, oa + [[(q + n, w) for q, w in r] for r in ob],
                     ia + [[(q + n, w) for q, w in r] for r in ib], ca + cb)
        ca, cb = both[:n], both[n:]
        cells, other = defaultdict(list), defaultdict(list)
        for p in range(n):
            cells[ca[p]].append(p)
            other[cb[p]].append(p)
        if {c: len(v) for c, v in cells.items()} != {c: len(v) for c, v in other.items()}:
            return None
        split = [c for c in cells if len(cells[c]) > 1]
        if not split:
            to = {cells[c][0]: other[c][0] for c in cells}
            return [to[p] for p in range(n)] if Counter((to[a], to[b], w) for a, b, w in ea) == goal else None
        c = min(split, key=lambda c: (len(cells[c]), c))
        fresh = max(both) + 1
        xs = list(ca)
        xs[cells[c][0]] = fresh
        for q in other[c]:
            ys = list(cb)
            ys[q] = fresh
            found = search(xs, ys)
            if found is not None:
                return found
        return None
    return search([rank[c] for c in la], [rank[c] for c in lb])


def marked(g, start=True, goal=True):
    label = [(start and p == 0, goal and g.goal[p]) for p in range(g.n)]
    return label, [(p, q, 0) for p in range(g.n) for q in g.out[p]]


def quick_key(labels, edges):
    """Equal for equal graphs. Different graphs may share a key."""
    out, into = typed(len(labels), edges)
    c = paint(len(labels), out, into, list(labels))
    rows = sorted({(c[p], labels[p], tuple(sorted((w, c[q]) for q, w in out[p]))) for p in range(len(labels))})
    return digest((sorted(Counter(c).items()), rows))


# ---- Independent parts ----------------------------------------------------

class Union:
    def __init__(self, n):
        self.up = list(range(n))

    def find(self, x):
        while self.up[x] != x:
            self.up[x] = x = self.up[self.up[x]]
        return x

    def join(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.up[max(a, b)] = min(a, b)
        return True


def groupings(k):
    """All ways to put k things into groups, most groups first."""
    found = []

    def go(i, code, top):
        if i == k:
            found.append((top, tuple(code)))
            return
        for c in range(top + 1):
            go(i + 1, code + [c], max(top, c + 1))
    go(0, [], 0)
    return [c for _, c in sorted(found, reverse=True)]


def independent_parts(g):
    """Sizes of the prime factors of the move graph under the Cartesian product, with
    one-way moves kept one-way. None if the graph is too big for this method."""
    near = g.near
    if sum(len(r) ** 2 for r in near) > 6_000_000:
        return None
    links = [set(r) for r in near]
    out = [set(r) for r in g.out]
    number, edges = {}, []
    for p in range(g.n):
        for q in near[p]:
            if p < q:
                number[p, q] = len(edges)
                edges.append((p, q))
    way = [2 if p in out[q] and q in out[p] else 1 if q in out[p] else -1 for p, q in edges]

    def edge(a, b):
        return number[(a, b) if a < b else (b, a)]

    def kind(a, b):
        w = way[edge(a, b)]
        return w if w == 2 or a < b else -w
    u = Union(len(edges))
    for x in range(g.n):
        for y, z in combinations(near[x], 2):
            if z in links[y]:
                u.join(edge(x, y), edge(x, z))
                continue
            a, b = (y, z) if len(links[y]) < len(links[z]) else (z, y)
            w = [v for v in links[a] if v != x and v in links[b]]
            if len(w) != 1 or w[0] in links[x]:
                u.join(edge(x, y), edge(x, z))
                continue
            w = w[0]
            u.join(edge(x, y), edge(z, w))
            u.join(edge(x, z), edge(y, w))
            if kind(x, y) != kind(z, w) or kind(x, z) != kind(y, w):
                u.join(edge(x, y), edge(x, z))

    def product(group, k):
        sizes, where = [], [()] * g.n
        for i in range(k):
            v = Union(g.n)
            for e, (p, q) in enumerate(edges):
                if group[u.find(e)] != i:
                    v.join(p, q)
            root = [v.find(p) for p in range(g.n)]
            sizes.append(len(set(root)))
            part = {(root[p], root[q], kind(p, q)) if root[p] < root[q] else (root[q], root[p], kind(q, p))
                    for e, (p, q) in enumerate(edges) if group[u.find(e)] == i}
            if len(part) * (g.n // sizes[-1]) != sum(group[u.find(e)] == i for e in range(len(edges))):
                return None
            where = [w + (r,) for w, r in zip(where, root)]
        if math.prod(sizes) != g.n or len(set(where)) != g.n:
            return None
        return sorted(sizes)

    # Distances from the ends of an edge show more edges that must share a factor.
    for trial in range(-1, 40):
        if trial >= 0:
            if trial >= len(edges):
                break
            e = trial * 7919 % len(edges)
            a, b = edges[e]
            da, db = spread(near, [a]), spread(near, [b])
            for f, (p, q) in enumerate(edges):
                if da[p] + db[q] != da[q] + db[p]:
                    u.join(e, f)
        roots = sorted({u.find(e) for e in range(len(edges))})
        if len(roots) <= 1:
            return [g.n] if g.n > 1 else []
        if trial in (-1, 4, 39) or trial == len(edges) - 1:
            sizes = product({r: i for i, r in enumerate(roots)}, len(roots))
            if sizes:
                return sizes
    if len(roots) > 9:
        return None
    for code in groupings(len(roots)):
        sizes = product(dict(zip(roots, code)), max(code) + 1)
        if sizes:
            return sizes
    return None


# ---- Loops ----------------------------------------------------------------

def loops(g, most=600000):
    """Loops of the move graph, and those left once two moves of different pieces that
    can be made in either order are allowed to swap (rank over the field of two)."""
    edges, number = [], {}
    for p in range(g.n):
        for q in g.near[p]:
            if p < q:
                number[p, q] = len(edges)
                edges.append((p, q))
    raw = len(edges) - g.n + 1
    squares = set()
    step = [{name: (to, piece) for to, name, piece, _ in row} for row in g.arcs]
    for p, row in enumerate(g.arcs):
        for (q, a, i, _), (r, b, j, _) in combinations(row, 2):
            if i == j or q == r:
                continue
            s, t = step[q].get(b), step[r].get(a)
            if s and t and s[0] == t[0] and s[0] != p and s[1] == j and t[1] == i:
                s = s[0]
                squares.add(tuple(sorted(number[min(x, y), max(x, y)]
                                         for x, y in ((p, q), (p, r), (q, s), (r, s)))))
                if len(squares) > most:
                    return raw, None
    pivots, rank = {}, 0
    for square in sorted(squares, key=lambda s: s[::-1]):
        column = set(square)
        while column:
            top = max(column)
            if top not in pivots:
                pivots[top] = column
                rank += 1
                break
            column = column ^ pivots[top]
        if rank == raw:
            break
    return raw, raw - rank


# ---- Buttons --------------------------------------------------------------

def group_order(perms):
    """Order of the group generated by permutations of 0..n-1. Orbit times stabilizer,
    with Schreier's generators for the stabilizer thinned out by Sims' filter."""
    gens = [tuple(p) for p in perms]
    order = 1
    while True:
        gens = [p for p in gens if any(x != i for i, x in enumerate(p))]
        if not gens:
            return order
        n = len(gens[0])

        def mul(a, b):
            return tuple(b[x] for x in a)

        def inverse(a):
            r = [0] * n
            for i, x in enumerate(a):
                r[x] = i
            return tuple(r)
        base = next(i for i in range(n) if any(p[i] != i for p in gens))
        reach, queue = {base: tuple(range(n))}, [base]
        for p in queue:
            for s in gens:
                if s[p] not in reach:
                    reach[s[p]] = mul(reach[p], s)
                    queue.append(s[p])
        order *= len(reach)
        kept = {}
        for p in queue:
            for s in gens:
                x = mul(mul(reach[p], s), inverse(reach[s[p]]))
                while True:
                    i = next((i for i in range(n) if x[i] != i), None)
                    if i is None:
                        break
                    if (i, x[i]) not in kept:
                        kept[i, x[i]] = x
                        break
                    x = mul(x, inverse(kept[i, x[i]]))
        gens = list(kept.values())


def button_facts(g):
    """(do all buttons commute, order of the group if all are permutations). Presses
    that change nothing are idle if every button always works and blocked if not."""
    step = [{name: to for to, name, _, _ in row} for row in g.arcs]
    names, always = range(g.names), g.puzzle.buttons == "always"

    def press(p, a):
        return None if p is None else step[p].get(a, p if always else None)
    commute = all(press(press(p, a), b) == press(press(p, b), a)
                  for p in range(g.n) for a, b in combinations(names, 2))
    maps = [[press(p, a) for p in range(g.n)] for a in names]
    order = None
    if all(None not in m and len(set(m)) == g.n for m in maps):
        if g.puzzle.perms:
            order = group_order(g.puzzle.perms)
        elif commute:
            order = g.n  # a commutative group that reaches every position moves each one
        elif g.n <= 150:
            order = group_order(maps)
    return commute, order


# ---- Solving --------------------------------------------------------------

def two_colourable(g):
    colour = [None] * g.n
    for s in range(g.n):
        if colour[s] is None:
            colour[s] = 0
            queue = [s]
            for p in queue:
                for q in g.near[p]:
                    if colour[q] is None:
                        colour[q] = 1 - colour[p]
                        queue.append(q)
                    elif colour[q] == colour[p]:
                        return False
    return True


def best_solution(g, ahead, back):
    """Among the shortest solutions one with the fewest changes of moving piece.
    Returns (changes, times a piece comes back after another one moved)."""
    length = back[0]
    if not length:
        return 0, 0
    layer = {0: {None: (0, None)}}
    trail = [layer]
    for d in range(length):
        nxt = {}
        for p, tails in layer.items():
            for to, _, piece, after in g.arcs[p]:
                if back[to] is None or ahead[to] != d + 1 or back[to] != length - d - 1:
                    continue
                for last, (runs, _) in tails.items():
                    cost = runs + (last != piece)
                    slot = nxt.setdefault(to, {})
                    if after not in slot or cost < slot[after][0]:
                        slot[after] = (cost, (p, last, piece))
        layer = nxt
        trail.append(layer)
    runs, at, last = min((c, p, a) for p, tails in layer.items() for a, (c, _) in tails.items())
    moved = []
    for d in range(length, 0, -1):
        prev, before, piece = trail[d][at][last][1]
        moved.append((piece, last))
        at, last = prev, before
    moved.reverse()
    who, order = {}, []
    for piece, after in moved:
        name = who.pop(piece, piece)
        who[after] = name
        if not order or order[-1] != name:
            order.append(name)
    return len(order) - 1, len(order) - len(set(order))


def fingerprint(puzzle):
    g = Graph(puzzle)
    f = {"name": puzzle.name, "family": puzzle.family, "positions": g.n, "moves": g.size,
         "reversible": g.reversible}
    goals = [p for p in range(g.n) if g.goal[p]]
    ahead, back = spread(g.out, [0]), spread(g.into, goals)
    f["goals"] = len(goals)
    f["dead_ends"] = sum(b is None for b in back)
    length = f["shortest"] = back[0]
    if length is not None:
        ways = {0: 1}
        for d in range(length):
            nxt = Counter()
            for p, w in ways.items():
                for q in g.out[p]:
                    if back[q] == length - d - 1:
                        nxt[q] += w
            ways = nxt
        f["solutions"] = sum(ways.values())
        f["ahead"] = sum(a < length for a in ahead)
        f["behind"] = sum(b is not None and b < length for b in back)
        f["changes"], f["comebacks"] = best_solution(g, ahead, back)
        # One solution without choices: after the first move the only other move goes back.
        at, before, free = 0, None, True
        while back[at]:
            if before is not None and len([q for q in g.out[at] if q != before]) > 1:
                free = False
            before, at = at, next(q for q in g.out[at] if back[q] == back[at] - 1)
        f["no_choice"] = free
    form = fair_form(g)
    f["fair"], f["fair_key"] = len(form[2]), digest(form)
    count = fair_form(g, True)
    f["counting"], f["counting_key"] = len(count[2]), digest(count)
    weak = stretched_form(g)
    f["stretched"], f["stretched_key"] = len(weak[1]), digest(weak)
    f["number"] = stretched_number(g)
    bare = shape(form)
    f["shape"], f["shape_key"] = len(bare[0]), quick_key(*bare)
    f["corridor"] = all(len([q for q in r if q != b]) <= 2 and b not in r for b, r in enumerate(form[2])) and \
        sum(map(len, form[2])) == 2 * len(form[2]) - 2
    f["two_colour"] = two_colourable(g)
    parts = independent_parts(g)
    f["parts"] = None if parts is None else "x".join(map(str, parts))
    f["part_count"] = None if parts is None else len(parts)
    f["loops_raw"], f["loops"] = loops(g)
    if puzzle.buttons:
        f["commute"], f["group"] = button_facts(g)
    if puzzle.misplaced and length is not None:
        wrong = [puzzle.misplaced(s) for s in g.states]
        if any((w == 0) != b for w, b in zip(wrong, g.goal)):
            raise ValueError(f"{puzzle.name}: the misplaced count must be zero exactly at the goal")
        better = [[q for q in row if wrong[q] < wrong[p]] for p, row in enumerate(g.out)]
        f["greedy_true"] = all(back[q] is not None and back[q] < back[p]
                               for p in range(g.n) if back[p] is not None for q in better[p])
        seen, queue, enough = {0}, [0], True
        for p in queue:
            if not g.goal[p] and not better[p]:
                enough = False
            for q in ([] if g.goal[p] else better[p]):
                if q not in seen:
                    seen.add(q)
                    queue.append(q)
        f["greedy_enough"] = enough
    if puzzle.known is not None and puzzle.known != length:
        raise ValueError(f"{puzzle.name}: shortest solution {length}, expected {puzzle.known}")
    f["note"] = puzzle.note
    return f, g


COLUMNS = ["name", "family", "positions", "moves", "goals", "reversible", "dead_ends", "shortest",
           "solutions", "fair", "counting", "stretched", "number", "shape", "corridor", "parts", "part_count",
           "loops_raw", "loops", "two_colour", "commute", "group", "greedy_true", "greedy_enough",
           "ahead", "behind", "changes", "comebacks", "no_choice", "fair_key", "counting_key",
           "stretched_key", "shape_key", "note"]


def coincidences(rows, graphs, board_limit=3000):
    """Groups of puzzles that agree at each level, strictest level first."""
    found = {}

    def classes(items, key, same=None):
        buckets = defaultdict(list)
        for i in items:
            buckets[key(i)].append(i)
        groups = []
        for bucket in buckets.values():
            left = []
            for i in bucket:
                for group in left:
                    if same is None or same(group[0], i):
                        group.append(i)
                        break
                else:
                    left.append([i])
            groups += left
        return groups

    def check(a, b):
        answer = same_graph(a, b)
        if answer == "unknown":
            print("undecided pair", file=sys.stderr)
        return isinstance(answer, list)
    everything = range(len(rows))
    small = [i for i in everything if rows[i]["positions"] <= board_limit]
    cache = {i: marked(graphs[i]) for i in everything if rows[i]["positions"] <= board_limit}
    bare = {i: marked(graphs[i], False, False) for i in small}
    # Puzzles over the limit are only compared when size and smallest form agree.
    found["copy"] = classes(everything, lambda i: (rows[i]["positions"], rows[i]["moves"], rows[i]["counting_key"]),
                            lambda i, j: check(cache.get(i) or marked(graphs[i]), cache.get(j) or marked(graphs[j])))
    found["board"] = classes(small, lambda i: (rows[i]["positions"], rows[i]["moves"], quick_key(*bare[i])),
                             lambda i, j: check(bare[i], bare[j]))
    for level in ("counting", "fair", "shape", "stretched"):
        found[level] = classes(everything, lambda i: rows[i][level + "_key"])
    return found


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("names", nargs="*", help="parts of puzzle names")
    ap.add_argument("--graph", help="JSON file with start, goal and edges")
    ap.add_argument("--csv", help="write the table here")
    ap.add_argument("--same", action="store_true", help="list puzzles that are the same")
    args = ap.parse_args()
    if args.graph:
        with open(args.graph, encoding="utf-8") as h:
            d = json.load(h)
        chosen = [Puzzle.from_graph(d.get("name", args.graph), d["start"], d["goal"], d["edges"],
                                    two_way=d.get("two_way", False))]
    else:
        from raw_types_puzzles import sample
        chosen = [p for p in sample() if not args.names or any(n.lower() in p.name.lower() for n in args.names)]
    rows, graphs = [], []
    for p in chosen:
        f, g = fingerprint(p)
        rows.append(f)
        graphs.append(g)
        if len(chosen) > 3:
            print(f"{f['name'][:44]:44} {f['positions']:7} fair {f['fair']:6} stretched {f['stretched']:2} "
                  f"shortest {f['shortest']} parts {f['parts']} loops {f['loops']}", flush=True)
        else:
            print("\n".join(f"{k:14} {f.get(k)}" for k in COLUMNS if f.get(k) is not None), "\n")
    if args.csv:
        with open(args.csv, "w", newline="", encoding="utf-8") as h:
            w = csv.DictWriter(h, COLUMNS, restval="", lineterminator="\n")
            w.writeheader()
            w.writerows({k: "" if v is None else int(v) if isinstance(v, bool) else v for k, v in f.items()} for f in rows)
    if args.same:
        for level, groups in coincidences(rows, graphs).items():
            print(f"\n== {level}: {len(groups)} different among {sum(map(len, groups))}")
            for group in groups:
                if len(group) > 1:
                    print("  " + " | ".join(rows[i]["name"] for i in group))


if __name__ == "__main__":
    main()
