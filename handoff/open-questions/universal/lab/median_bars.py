"""From a median graph to sliding bars.

Give a finite graph. The program proves that it is not a median graph, or prints the fewest bars that
show every vertex as one pose, the contacts between them, and how the bars can be laid in two directions.
See research/bars/median_bars.md.

    python -B lab/median_bars.py 0-1 0-2 0-3 0-4 0-5       a star with five tips
    python -B lab/median_bars.py --demo                    the worked example and its stud layout

Words used below.
  wall      a class of parallel edges. Removing it leaves two half-spaces, given as bit masks of vertices.
  half      number 2w for the side of wall w that holds vertex 0 and 2w+1 for the other side.
  bar       a list of halves, each containing the next. The bar stands at place p when the vertex lies in
            the first p of them.
  contact   (i, s, a, k, t, b): bar i may not be in the corner (s, a) while bar k is in the corner (t, b).
            The corner ('>', a) holds the places a, a+1, ... and ('<', a) the places 0, ..., a-1.
"""
from collections import deque
from itertools import combinations, permutations, product
import sys


# ---------------------------------------------------------------- graphs

def graph(edges, n=None):
    """Neighbour sets of a simple graph on 0..n-1."""
    edges = [tuple(e) for e in edges]
    n = n or 1+max((max(e) for e in edges), default=0)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if u == v:
            raise ValueError("a loop at %d" % u)
        adj[u].add(v)
        adj[v].add(u)
    return adj


def distances(adj):
    table = []
    for s in range(len(adj)):
        d = [-1]*len(adj)
        d[s] = 0
        line = deque([s])
        while line:
            u = line.popleft()
            for v in adj[u]:
                if d[v] < 0:
                    d[v] = d[u]+1
                    line.append(v)
        table.append(d)
    return table


def not_median(adj, d=None):
    """None for a median graph. Otherwise a reason that can be checked by hand:
    ('apart', u, v) no path joins u and v,
    ('medians', x, y, z, [m, ...]) these three vertices have no median or more than one."""
    d = d or distances(adj)
    n = len(adj)
    for v in range(n):
        if d[0][v] < 0:
            return 'apart', 0, v
    between = [[0]*n for _ in range(n)]
    for u in range(n):
        for v in range(u, n):
            m = 0
            for w in range(n):
                if d[u][w]+d[w][v] == d[u][v]:
                    m |= 1 << w
            between[u][v] = between[v][u] = m
    for x, y, z in combinations(range(n), 3):
        m = between[x][y] & between[y][z] & between[x][z]
        if m == 0 or m & (m-1):
            return 'medians', x, y, z, [w for w in range(n) if m >> w & 1]
    return None


def halves(adj, d=None):
    """The half-spaces of a median graph, two for each wall, as bit masks."""
    d = d or distances(adj)
    n = len(adj)
    full = (1 << n)-1
    seen = []
    for u in range(n):
        for v in adj[u]:
            if u < v:
                near = sum(1 << w for w in range(n) if d[w][u] < d[w][v])
                near = near if near & 1 else full ^ near
                if near not in seen:
                    seen.append(near)
    seen.sort(key=lambda m: (bin(m).count('1'), m))
    return [h for m in seen for h in (m, full ^ m)]


# ---------------------------------------------------------------- matching

def matching(n, adj):
    """A largest matching of any graph, by Edmonds' blossom algorithm. mate[v] is -1 for a free vertex."""
    mate = [-1]*n
    for root in range(n):
        if mate[root] >= 0:
            continue
        parent, base = [-1]*n, list(range(n))
        used, blossom = [False]*n, [False]*n
        used[root] = True
        line, end = deque([root]), -1

        def meet(a, b):
            seen = set()
            while True:
                a = base[a]
                seen.add(a)
                if mate[a] < 0:
                    break
                a = parent[mate[a]]
            while base[b] not in seen:
                b = parent[mate[base[b]]]
            return base[b]

        def mark(v, b, child):
            while base[v] != b:
                blossom[base[v]] = blossom[base[mate[v]]] = True
                parent[v] = child
                child = mate[v]
                v = parent[mate[v]]

        while line and end < 0:
            v = line.popleft()
            for w in adj[v]:
                if base[v] == base[w] or mate[v] == w:
                    continue
                if w == root or (mate[w] >= 0 and parent[mate[w]] >= 0):
                    b = meet(v, w)
                    for i in range(n):
                        blossom[i] = False
                    mark(v, b, w)
                    mark(w, b, v)
                    for i in range(n):
                        if blossom[base[i]]:
                            base[i] = b
                            if not used[i]:
                                used[i] = True
                                line.append(i)
                elif parent[w] < 0:
                    parent[w] = v
                    if mate[w] < 0:
                        end = w
                        break
                    used[mate[w]] = True
                    line.append(mate[w])
        while end >= 0:
            v = parent[end]
            end2 = mate[v]
            mate[end], mate[v] = v, end
            end = end2
    return mate


# ---------------------------------------------------------------- bars

def inside(a, b):
    return a & ~b == 0


def covers(H):
    """Pairs (g, h) of halves that are disjoint with no half-space strictly between g and the other side
    of h. These are exactly the contacts that cannot be left out."""
    n = len(H)
    out = []
    for g in range(n):
        for h in range(g+1, n):
            if g//2 != h//2 and H[g] & H[h] == 0:
                far = H[h ^ 1]
                if not any(l//2 not in (g//2, h//2) and inside(H[g], H[l]) and inside(H[l], far)
                           for l in range(n)):
                    out.append((g, h))
    return out


def string_up(H, links):
    """Bars from links. A link (g, h) joins two walls end to end, where the other side of g lies in h."""
    mate = {}
    for g, h in links:
        mate[g], mate[h] = h, g
    bars, done = [], set()
    for h in range(len(H)):
        if h//2 in done or h in mate:
            continue
        up, bar = h ^ 1, [h ^ 1]                      # start at a free end and climb away from it
        done.add(h//2)
        while up in mate:
            up = mate[up] ^ 1
            bar.append(up)
            done.add(up//2)
        bars.append(bar)
    return [b if b[0] & 1 else [x ^ 1 for x in reversed(b)] for b in bars]


def fewest_bars(H, colour=None, tied=()):
    """The fewest bars for these half-spaces (Eppstein's matching). With a colour for every wall only
    walls of one colour share a bar, and the links in `tied` are kept."""
    n = len(H)
    fixed = {h for pair in tied for h in pair}
    adj = [[] for _ in range(n)]
    for g, h in combinations(range(n), 2):
        if g//2 != h//2 and g not in fixed and h not in fixed and inside(H[g ^ 1], H[h]) \
                and (colour is None or colour[g//2] == colour[h//2]):
            adj[g].append(h)
            adj[h].append(g)
    mate = matching(n, adj)
    return string_up(H, list(tied)+[(g, h) for g, h in enumerate(mate) if g < h])


def place(H, bars, v):
    return tuple(sum(H[h] >> v & 1 for h in bar) for bar in bars)


def contact_list(H, bars):
    """The essential contacts between different bars."""
    where = {}
    for i, bar in enumerate(bars):
        for a, h in enumerate(bar):
            where[h], where[h ^ 1] = (i, '>', a+1), (i, '<', a+1)
    out = []
    for g, h in covers(H):
        p, q = sorted((where[g], where[h]))
        if p[0] != q[0]:
            out.append(p+q)
    return sorted(out)


def hit(side, a, x):
    return x >= a if side == '>' else x < a


def poses(tops, contacts):
    """Every legal pose, bar by bar."""
    n = len(tops)
    upto = [[] for _ in range(n)]
    for c in contacts:
        upto[max(c[0], c[3])].append(c)
    out = [()]
    for i in range(n):
        out = [q for p in out for q in (p+(x,) for x in range(tops[i]+1))
               if not any(hit(s, a, q[g]) and hit(t, b, q[h]) for g, s, a, h, t, b in upto[i])]
    return out


def steps(p, legal):
    for i, x in enumerate(p):
        for y in (x-1, x+1):
            q = p[:i]+(y,)+p[i+1:]
            if q in legal:
                yield q


def gives_back(adj, H, bars, contacts):
    """True if the legal poses are the vertices, once each, and the steps are exactly the edges."""
    at = {place(H, bars, v): v for v in range(len(adj))}
    legal = set(poses([len(b) for b in bars], contacts))
    return len(at) == len(adj) and set(at) == legal and \
        all({at[q] for q in steps(p, legal)} == adj[v] for p, v in at.items())


def compile_graph(adj):
    """(H, bars, contacts) with the fewest bars, or ValueError with the reason."""
    d = distances(adj)
    bad = not_median(adj, d)
    if bad:
        raise ValueError(bad)
    H = halves(adj, d)
    bars = fewest_bars(H)
    contacts = contact_list(H, bars)
    return H, bars, contacts


# ---------------------------------------------------------------- directions

def touching(contacts):
    return {(c[0], c[3]) for c in contacts}


def two_sides(n, pairs):
    """A side 0 or 1 for each bar such that every pair crosses, or None."""
    near = [[] for _ in range(n)]
    for i, k in pairs:
        near[i].append(k)
        near[k].append(i)
    side = [None]*n
    for s in range(n):
        if side[s] is None:
            side[s] = 0
            line = [s]
            while line:
                u = line.pop()
                for v in near[u]:
                    if side[v] is None:
                        side[v] = 1-side[u]
                        line.append(v)
                    elif side[v] == side[u]:
                        return None
    return side


def crossing_bars(H, k=2, enough=None):
    """The fewest bars in k directions that need no extra bar, as (bars, side), or None if there are none.
    Every wall gets a direction. Walls of one direction that need a contact must share a bar, so each half
    may meet at most one such wall. `enough` stops the search at that number of bars."""
    m = len(H)//2
    need = covers(H)
    by = [[] for _ in H]
    for g, h in need:
        by[g].append(h)
        by[h].append(g)
    best = [None]
    colour = [None]*m

    def fits(w):
        for g in (2*w, 2*w+1):
            same = [h for h in by[g] if colour[h//2] == colour[w]]
            if len(same) > 1:
                return False
            for h in same:
                if sum(colour[l//2] == colour[w] for l in by[h]) > 1:
                    return False
        return True

    order, left = [], set(range(m))                  # walls in an order in which each meets earlier ones
    while left:
        w = max(left, key=lambda w: (sum(h//2 in order for g in (2*w, 2*w+1) for h in by[g]),
                                     len(by[2*w])+len(by[2*w+1])))
        order.append(w)
        left.remove(w)

    def go(r, used):
        if best[0] and enough is not None and len(best[0][0]) <= enough:
            return
        if r == m:
            tied = [(g ^ 1, h ^ 1) for g, h in need if colour[g//2] == colour[h//2]]
            bars = fewest_bars(H, colour, tied)
            if best[0] is None or len(bars) < len(best[0][0]):
                best[0] = bars, [colour[b[0]//2] for b in bars]
            return
        w = order[r]
        for c in range(min(k, used+1)):
            colour[w] = c
            if fits(w):
                go(r+1, max(used, c+1))
        colour[w] = None

    go(0, 0)
    return best[0]


# ---------------------------------------------------------------- relay bars

def schedules(H, bars, side, s):
    """What one relay bar across the bars of side s can settle. Yields (settled, line), largest sets only.
    `line` gives an interval of relay places to every half that is listed, and all others may see the
    whole relay."""
    wall_bar = {h//2: i for i, bar in enumerate(bars) for h in bar}
    need = [(g, h) for g, h in covers(H)
            if wall_bar[g//2] != wall_bar[h//2] and side[wall_bar[g//2]] == s == side[wall_bar[h//2]]]
    names = sorted({h for pair in need for h in pair})
    must = {(g, h) for g in names for h in names if g//2 == h//2 or H[g] & H[h]}
    found = {}
    wanted = {frozenset(p) for p in need}

    def go(line, settled, left):                     # intervals by their left ends, from right to left
        if not left:
            found.setdefault(frozenset(settled), tuple(line))
            return
        for g in left:
            new = []
            for h in line:
                if (g, h) in must:
                    break
                if frozenset((g, h)) in wanted:
                    new.append(frozenset((g, h)))
            go(line+[g], settled+new, [h for h in left if h != g])

    go([], [], names)
    top = [f for f in found if not any(f < e for e in found)]
    return wanted, [(f, intervals(found[f], must)) for f in top]


def intervals(line, must):
    """Left ends in the given order from right to left, right ends as short as the overlaps allow."""
    left = {g: len(line)-1-r for r, g in enumerate(line)}
    return {g: (left[g], max([left[h] for h in line if (g, h) in must and left[h] >= left[g]]))
            for g in line}


def relay_plan(H, bars, side, s):
    """The fewest relay bars that settle all contacts inside side s, as a list of interval tables."""
    wanted, found = schedules(H, bars, side, s)
    for r in range(len(wanted)+1):
        for pick in combinations(found, r):
            if frozenset().union(*[f for f, _ in pick]) == wanted:
                return [line for _, line in pick]
    raise AssertionError("one relay settles any single contact")


def fewest_relays(H, bars):
    """(number, side, [(across, intervals), ...]) over all ways to lay the given bars in two directions."""
    best = None
    for rest in product((0, 1), repeat=len(bars)-1):
        side = (0,)+rest
        plan = []
        for s in (0, 1):
            plan += [(s, line) for line in relay_plan(H, bars, side, s)]
            if best and len(plan) >= best[0]:
                break
        else:
            best = len(plan), side, plan
            if not plan:
                break
    return best


def with_relays(H, bars, side, plan):
    """Places and contacts of the whole machine. Relays come after the visible bars."""
    where = {h: (i, '>', a+1) for i, bar in enumerate(bars) for a, h in enumerate(bar)}
    where.update({h ^ 1: (i, '<', a+1) for i, bar in enumerate(bars) for a, h in enumerate(bar)})
    tops = [len(b) for b in bars]
    contacts = [c for c in contact_list(H, bars) if side[c[0]] != side[c[3]]]
    for s, line in plan:
        r, end = len(tops), max(b for _, b in line.values())
        tops.append(end)
        for h, (lo, hi) in sorted(line.items()):
            if lo > 0:
                contacts.append(where[h]+(r, '<', lo))
            if hi < end:
                contacts.append(where[h]+(r, '>', hi+1))
    return tops, contacts


def exact(adj, H, bars, tops, contacts):
    """Checks a machine with relays by listing all poses. Every vertex has poses, they are joined by relay
    steps alone, every edge is one step of a visible bar, and nothing else is legal."""
    k = len(bars)
    at = {place(H, bars, v): v for v in range(len(adj))}
    legal = set(poses(tops, contacts))
    over = {}
    for p in legal:
        if p[:k] not in at:
            return False
        over.setdefault(at[p[:k]], set()).add(p)
    if len(over) != len(adj):
        return False
    for v, group in over.items():
        seen = {min(group)}
        line = list(seen)
        while line:
            for q in steps(line.pop(), group):
                if q not in seen:
                    seen.add(q)
                    line.append(q)
        if seen != group:
            return False
        if {at[q[:k]] for p in group for q in steps(p, legal)}-{v} != adj[v]:
            return False
    return True


def tree_machine(adj, root=0):
    """Two relays serve every tree. One two-place bar for each edge, in the direction given by the parity
    of its depth. Returns (H, bars, side, plan) for with_relays."""
    H = halves(adj)
    full = (1 << len(adj))-1
    side, plan = [0]*(len(H)//2), [(0, {}), (1, {})]
    clock = [0, 0]

    def visit(v, up, depth):
        """Give the far side of each edge below v an interval that holds those of its descendants."""
        for w in sorted(adj[v]-{up}):
            s = depth % 2
            below = reach(adj, w, v)
            h = H.index(below)
            side[h//2] = s
            a = clock[s]
            visit(w, v, depth+1)
            if clock[s] == a:
                clock[s] += 1
            plan[s][1][h] = a, clock[s]-1

    visit(root, None, 0)
    bars = [[h+1] if H[h] >> 0 & 1 else [h] for h in range(0, len(H), 2)]
    return H, bars, side, [p for p in plan if p[1]]


def reach(adj, w, v):
    """The branch at w after the edge from v to w is cut, as a bit mask."""
    seen, line = {w}, [w]
    while line:
        for u in adj[line.pop()]:
            if u not in seen and u != v:
                seen.add(u)
                line.append(u)
    return sum(1 << u for u in seen)


# ---------------------------------------------------------------- studs with real sizes

# All lengths in tenths of a millimetre.
PITCH = 100        # from place to place
PIN = 25           # half the side of a square pin
REACH = 75         # a block stops the middle of a pin this far before the closed place
RIM = 10           # plate beyond the outermost block
GAP = 20           # between the fields of two crossings on one plate
RIB = 40           # wall between two plates
AIR = 5            # on each side of a bar
STRIP = 50         # half the width of an upper bar
TAIL = 30          # upper bar beyond its outermost pin
HEIGHTS = {'plate': (0, 40), 'block': (40, 80), 'rib': (0, 84), 'pin': (46, 84), 'upper bar': (84, 124)}


def layout(tops, contacts, side):
    """Studs for bars in two directions. Bars of side 0 are plates that slide along x and carry blocks.
    Bars of side 1 lie across them, slide along y and carry one pin for every plate they touch.
    Everything is drawn with all bars at place 0. A box is (x0, x1, y0, y1)."""
    low = [i for i, s in enumerate(side) if s == 0]
    high = [k for k, s in enumerate(side) if s == 1]
    if any(side[c[0]] == side[c[3]] for c in contacts):
        raise ValueError("two bars of one direction touch")
    a = PITCH*max(tops[i] for i in low)
    b = PITCH*max(tops[k] for k in high)
    X = {k: r*(a+2*PIN+GAP) for r, k in enumerate(high)}
    Y = {i: r*(b+2*PIN+2*RIM+2*AIR+RIB) for r, i in enumerate(low)}
    plates, bars, blocks, pins = {}, {}, [], {}
    for i in low:
        plates[i] = (-PITCH*tops[i]-PIN-RIM, max(X.values())+PIN+RIM, Y[i]-PIN-RIM, Y[i]+b+PIN+RIM)
    for k in high:
        bars[k] = (X[k]-STRIP, X[k]+STRIP, -PIN-TAIL, max(Y.values())+PIN+TAIL)
    for c in contacts:
        (i, s, p), (k, t, q) = sorted((c[:3], c[3:]), key=lambda e: side[e[0]])
        # where the middle of the pin may not be, seen from the plate, then made smaller by the pin
        u = (-PITCH*tops[i]-PIN, -PITCH*p+REACH-PIN) if s == '>' else (-PITCH*(p-1)-REACH+PIN, PIN)
        v = (PITCH*q-REACH+PIN, PITCH*tops[k]+PIN) if t == '>' else (-PIN, PITCH*(q-1)+REACH-PIN)
        blocks.append((i, k, (X[k]+u[0], X[k]+u[1], Y[i]+v[0], Y[i]+v[1])))
        pins[i, k] = (X[k]-PIN, X[k]+PIN, Y[i]-PIN, Y[i]+PIN)
    return {'plates': plates, 'bars': bars, 'blocks': blocks, 'pins': pins}


def shift(box, dx, dy):
    return box[0]+dx, box[1]+dx, box[2]+dy, box[3]+dy


def room(a, b):
    """The gap between two boxes along the better axis. Negative means that they overlap by so much."""
    return max(a[0]-b[1], b[0]-a[1], a[2]-b[3], b[2]-a[3])


def check_layout(tops, contacts, side, parts):
    """Least gap of every pin during every legal step, least overlap in every closed position, and the
    least gap of any pin from blocks that are not meant for it. Plates and bars stay apart."""
    free, closed, strange = [], [], []
    for (i, k), pin in parts['pins'].items():
        mine = [b for j, l, b in parts['blocks'] if (j, l) == (i, k)]
        other = [b for j, l, b in parts['blocks'] if (j, l) != (i, k)]
        mix = [c if c[0] == i else c[3:]+c[:3] for c in contacts if {c[0], c[3]} == {i, k}]
        shut = {(x, y) for x in range(tops[i]+1) for y in range(tops[k]+1)
                if any(hit(s, a, x) and hit(t, b, y) for _, s, a, _, t, b in mix)}
        for x in range(tops[i]+1):
            for y in range(tops[k]+1):
                here = shift(pin, -PITCH*x, PITCH*y)     # as seen from the plate
                if (x, y) in shut:
                    closed.append(-min(room(here, b) for b in mine))
                    continue
                for dx, dy in ((0, 0), (1, 0), (0, 1)):
                    if x+dx <= tops[i] and y+dy <= tops[k] and (x+dx, y+dy) not in shut:
                        end = shift(here, -PITCH*dx, PITCH*dy)
                        path = (min(here[0], end[0]), max(here[1], end[1]),
                                min(here[2], end[2]), max(here[3], end[3]))
                        free += [room(path, b) for b in mine]
        sweep = (pin[0]-PITCH*tops[i], pin[1], pin[2], pin[3]+PITCH*tops[k])
        plate = parts['plates'][i]
        assert plate[0] < sweep[0] and sweep[1] < plate[1] and plate[2] < sweep[2] and sweep[3] < plate[3]
        for j, l, b in parts['blocks']:
            if (j, l) != (i, k):
                if j == i:
                    strange.append(room(sweep, b))
                else:                                    # another plate, which slides by itself
                    strange.append(room((pin[0], pin[1], pin[2], sweep[3]), (b[0], b[1]+PITCH*tops[j], b[2], b[3])))
    wide = [room(p, q) for p, q in combinations([(0, 1, p[2], p[3]) for p in parts['plates'].values()], 2)]
    wide += [room(p, q) for p, q in combinations([(p[0], p[1], 0, 1) for p in parts['bars'].values()], 2)]
    return {'free': min(free), 'closed': min(closed, default=None), 'strange': min(strange, default=None),
            'apart': min(wide, default=None)}


def drift(tops, parts, side, error=1):
    """How far a pin can be from its place on the plate, along x and along y, when every surface is off by
    at most `error`, and bars shift and turn in their channels as far as they can. In the plane only."""
    p = AIR+2*error
    plate = min(b[1]-b[0] for b in parts['plates'].values())
    half = max(b[3]-b[2] for b in parts['plates'].values())/2
    bar = min(b[3]-b[2] for b in parts['bars'].values())
    far = max(b[1]-b[0] for b in parts['plates'].values())+PITCH*max(tops)
    long = max(b[3]-b[2] for b in parts['bars'].values())+PITCH*max(tops)
    turn, lean = 2*p/plate, 2*p/bar
    return p+half*turn+far*turn*turn+2*error, p+long*lean*lean+2*error


# ---------------------------------------------------------------- worked example

# Four bars with four places. Bars A and B slide along x, bars C and D along y. One block at each crossing.
DEMO_TOPS = [3, 3, 3, 3]
DEMO_SIDE = [0, 0, 1, 1]
DEMO = [(0, '<', 2, 2, '>', 1), (0, '>', 3, 3, '<', 2), (1, '>', 2, 2, '<', 2), (1, '<', 2, 3, '>', 1)]


def board(tops, contacts, side, names="ABCDEFGH"):
    """Every crossing as a small map. Places of the upper bar go up, places of the plate go right."""
    low = [i for i, s in enumerate(side) if s == 0]
    high = [k for k, s in enumerate(side) if s == 1]
    lines = []
    for i in reversed(low):
        for y in reversed(range(max(tops[k] for k in high)+1)):
            row = []
            for k in high:
                mix = [c if c[0] == i else c[3:]+c[:3] for c in contacts if {c[0], c[3]} == {i, k}]
                row.append(" ".join(' ' if y > tops[k] else '#' if any(
                    hit(s, a, x) and hit(t, b, y) for _, s, a, _, t, b in mix) else '.'
                    for x in range(tops[i]+1)))
            lines.append("  %d  " % y+"     ".join(row))
        lines.append("     "+"     ".join((names[i]+" right, "+names[k]+" up").ljust(2*tops[i]+1)
                                          for k in high))
        lines.append("")
    return "\n".join(lines)


def demo():
    tops, contacts, side = DEMO_TOPS, DEMO, DEMO_SIDE
    P = poses(tops, contacts)
    at = {p: v for v, p in enumerate(P)}
    adj = [{at[q] for q in steps(p, at)} for p in P]
    H = halves(adj)
    out = ["%d poses, %d steps. Median graph: %s. Fewest bars for this graph: %d." % (
        len(P), sum(map(len, adj))//2, "no" if not_median(adj) else "yes", len(fewest_bars(H)))]
    d = distances(adj)[at[0, 0, 0, 0]]
    out.append("From all bars at 0 to all bars at 3: %d steps, the farthest pair of poses: %s." % (
        d[at[3, 3, 3, 3]], "yes" if max(map(max, distances(adj))) == d[at[3, 3, 3, 3]] else "no"))
    out += [say(c, "ABCD") for c in contacts]+["", board(tops, contacts, side)]
    parts = layout(tops, contacts, side)
    mm = lambda b: "x %6.1f to %6.1f   y %6.1f to %6.1f" % tuple(v/10 for v in b)
    for i, b in parts['plates'].items():
        out.append("plate %s    %s" % ("ABCD"[i], mm(b)))
    for i, k, b in parts['blocks']:
        out.append("block %s%s   %s   on plate %s" % ("ABCD"[i], "ABCD"[k], mm(b), "ABCD"[i]))
    for k, b in parts['bars'].items():
        out.append("bar %s      %s" % ("ABCD"[k], mm(b)))
    for (i, k), b in sorted(parts['pins'].items()):
        out.append("pin %s%s     %s   under bar %s" % ("ABCD"[i], "ABCD"[k], mm(b), "ABCD"[k]))
    out.append("heights    "+", ".join("%s %.1f to %.1f" % (n, a/10, b/10) for n, (a, b) in HEIGHTS.items()))
    r = check_layout(tops, contacts, side, parts)
    out.append("least gap on legal steps %.1f, least overlap when closed %.1f, other blocks at least %.1f away, "
               "neighbouring bars %.1f apart" % tuple(r[k]/10 for k in ('free', 'closed', 'strange', 'apart')))
    dx, dy = drift(tops, parts, side)
    out.append("drift with 0.1 mm error at most %.2f along x and %.2f along y, allowed %.1f" % (
        dx/10, dy/10, min(REACH-PITCH/2, PITCH-REACH)/10))
    return "\n".join(out)


# ---------------------------------------------------------------- reading and printing

def say(c, names=None):
    i, s, a, k, t, b = c
    f = lambda j, s, a: "bar %s at %s" % (names[j] if names else j+1, "%d or more" % a if s == '>' else
                                         "%d or less" % (a-1))
    return "never %s with %s" % (f(i, s, a), f(k, t, b))


def report(adj):
    lines = []
    d = distances(adj)
    bad = not_median(adj, d)
    if bad:
        if bad[0] == 'apart':
            return "Not a median graph. No path joins %d and %d." % bad[1:]
        x, y, z, m = bad[1:]
        return "Not a median graph. The vertices %d, %d and %d have %s." % (
            x, y, z, "no median" if not m else "the medians "+", ".join(map(str, m)))
    H = halves(adj, d)
    bars = fewest_bars(H)
    contacts = contact_list(H, bars)
    lines.append("Median graph with %d vertices and %d walls. Fewest bars: %d." % (len(adj), len(H)//2, len(bars)))
    flat = crossing_bars(H, 2, len(bars)) if len(H)//2 <= 24 else None
    if flat:
        bars, side = flat
        contacts = contact_list(H, bars)
        lines.append("Two directions, no relay bar: %d bars." % len(bars))
    else:
        side = None
        lines.append("No set of bars in two directions carries this graph without a relay bar.")
    for i, b in enumerate(bars):
        lines.append("  bar %d%s, places 0 to %d" % (i+1, "" if side is None else " across" if side[i] == 0 else
                                                    " along", len(b)))
    for c in contacts:
        lines.append("  "+say(c))
    lines.append("Places of each vertex: "+", ".join("%d %s" % (v, "".join(map(str, place(H, bars, v))))
                                                    for v in range(len(adj))))
    lines.append("All legal poses listed again: "+("the graph comes back." if gives_back(adj, H, bars, contacts)
                                                   else "MISMATCH"))
    return "\n".join(lines)


if __name__ == '__main__':
    args = sys.argv[1:]
    if args == ['--demo']:
        print(demo())
    elif args:
        print(report(graph([tuple(map(int, e.split('-'))) for e in args])))
    else:
        print(__doc__)
