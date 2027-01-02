"""Machines whose posts are the missing moves of a puzzle.

Constructors for research/bars/weave_board.md, keep_one_in.md, relay_bars.md, on_rails.md and one_plate.md.
A puzzle is a number n of states 0..n-1 and a list of pairs joined by one move.

weave(n, edges, inner)   settings of the crossing board, as pairs of bit masks (bars in on the left, bars in on top)

Everything else is a Machine. Bar i has the positions 0..size[i]-1. The set no[i, j] with i < j lists the position
pairs that rigid parts forbid. A pose is legal when none of its pairs is listed. One step moves one bar by one.
sign(pose) is the state that the pose shows, or None on the way between two states.

rulers(n, arcs)          two rulers and a latch. The arc (i, j) opens the hole at ruler marks i and j
relay(m, bar, cuts)      several short bars take over from each other instead of one long bar
woven(n, arcs, a, b)     a + b + 1 bars from the two rulers
tight(n, edges)          two rulers with two places per state and a latch with seven
rails(n, arcs)           two rulers and a latch on which no two moves can ever be exchanged
plate(n), vault(n, bars) no removable post at all. The start chooses the graph. 2n + 1 bars, or any number from three on
chain(n), press(n)       keep at least one of n bars in, without or with hidden bars
arrow_board(n, edges)    the crossing board whose sides never become empty, 2n bars and nothing hidden

Run  python -B lab/weave_board.py 5 01 12 23 34 40  to see the board and a shortest play from state 0 to the last state.
"""
from collections import deque, namedtuple
from itertools import combinations
import sys

Machine = namedtuple('Machine', 'size no sign')
Gate = namedtuple('Gate', 'n tracks clash')


def near(n, edges):
    """Closed neighbourhoods as bit masks."""
    out = [1 << i for i in range(n)]
    for a, b in edges:
        out[a] |= 1 << b
        out[b] |= 1 << a
    return out


def weave(n, edges, inner=False):
    """All settings with at least one bar in on each side and no post hit.
    With inner there are also posts within each side, between two bars whose states are neither equal nor joined."""
    nb = near(n, edges)
    meet = [(1 << n)-1]*(1 << n)
    for s in range(1, 1 << n):
        low = s & -s
        meet[s] = meet[s ^ low] & nb[low.bit_length()-1]
    good = [s > 0 and (not inner or s & ~meet[s] == 0) for s in range(1 << n)]
    out = set()
    for s in range(1, 1 << n):
        t = meet[s] if good[s] else 0
        while t:
            if good[t]:
                out.add((s, t))
            t = (t-1) & meet[s]
    return out


def legal(m, pose):
    return all((pose[i], pose[j]) not in bad for (i, j), bad in m.no.items())


def poses(m):
    """All legal poses, by adding one bar at a time."""
    rows = [()]
    for k, size in enumerate(m.size):
        checks = [(i, m.no[i, k]) for i in range(k) if m.no.get((i, k))]
        rows = [p+(a,) for p in rows for a in range(size) if all((p[i], a) not in bad for i, bad in checks)]
    return rows


def slides(pose):
    for i, a in enumerate(pose):
        yield pose[:i]+(a-1,)+pose[i+1:]
        yield pose[:i]+(a+1,)+pose[i+1:]


def rulers(n, arcs):
    """Bars u and v have the marks r, k and a gap for each state. The latch has three places.
    Place 0 holds u in one cell and frees v. Place 2 does the opposite. Place 1 needs both on a mark k."""
    size, arcs = 3*n-1, set(arcs)
    chips = {(3*i+1, 3*j+1) for i in range(n) for j in range(n) if i != j and (i, j) not in arcs}
    hold = {(a, 0) for a in range(size) if a % 3 == 2} | {(a, 1) for a in range(size) if a % 3 != 1}
    lift = {(a, 2) for a in range(size) if a % 3 == 2} | {(a, 1) for a in range(size) if a % 3 != 1}

    def sign(p):
        a, b = p[0]//3, p[1]//3
        return (a, a if a == b else None, b)[p[2]]
    return Machine((size, size, 3), {(0, 1): chips, (0, 2): hold, (1, 2): lift}, sign)


def relay(m, bar, cuts):
    """Cut the track of one bar before each position in cuts. Every piece gets a waiting place in front, except the
    first, and a done place behind, except the last. A handover passes through a pose with both pieces on duty."""
    marks = [0]+sorted(cuts)+[m.size[bar]]
    parts = [range(a, b) for a, b in zip(marks, marks[1:])]
    k = len(parts)
    shown = []                         # what each place of each piece stands for
    for p, part in enumerate(parts):
        shown.append((['wait'] if p else [])+list(part)+(['done'] if p < k-1 else []))
    spot = [i if i < bar else i+k-1 for i in range(len(m.size))]
    size = m.size[:bar]+tuple(map(len, shown))+m.size[bar+1:]
    no = {}
    for (i, j), bad in m.no.items():
        if bar not in (i, j):
            no[spot[i], spot[j]] = set(bad)
            continue
        for p in range(k):
            if i == bar:
                no[bar+p, spot[j]] = {(x, b) for x, a in enumerate(shown[p]) for b in range(m.size[j]) if (a, b) in bad}
            else:
                no[spot[i], bar+p] = {(a, x) for a in range(m.size[i]) for x, b in enumerate(shown[p]) if (a, b) in bad}
    for p, q in combinations(range(k), 2):
        bad = set()
        for x, a in enumerate(shown[p]):
            for y, b in enumerate(shown[q]):
                fine = a == 'done' or b == 'wait'
                if q == p+1:
                    fine = (a == 'done') != (b == 'wait') or (a, b) == (parts[p][-1], parts[q][0])
                if not fine:
                    bad.add((x, y))
        no[bar+p, bar+q] = bad

    def sign(pose):
        for p in range(k):
            a = shown[p][pose[bar+p]]
            if a not in ('wait', 'done'):
                return m.sign(pose[:bar]+(a,)+pose[bar+k:])
    return Machine(size, no, sign)


def woven(n, arcs, a, b, start=rulers):
    """The two rulers of a three-bar machine cut into a and b pieces of nearly equal length."""
    m = start(n, arcs)
    wide, long, _ = m.size
    m = relay(m, 1, [long*t//b for t in range(1, b)])
    return relay(m, 0, [wide*t//a for t in range(1, a)])


def tight(n, edges):
    """Two places per state. The latch visits the even states on u, the even ones on v, the odd ones on u, the odd ones on v."""
    size, edges = 2*n, {tuple(sorted(e)) for e in edges}
    chips = set()
    for i in range(n):
        for j in range(n):
            pair = tuple(sorted((i, j)))
            fine = i == j or pair in edges and (i < j if i % 2 == j % 2 else i % 2 == 1)
            if not fine:
                chips.add((2*i+1, 2*j+1))
    # places of the latch: u holds even, both even, v holds even, u odd and v even, u holds odd, both odd, v holds odd
    def hold(c, a, side):
        state, mark = a//2, a % 2
        if c % 2:
            want = {1: (0, 0), 3: (1, 0), 5: (1, 1)}[c][side]
            return mark == 1 and state % 2 == want
        return (c//2) % 2 != side or state % 2 == c//4
    no = {(0, 1): chips}
    for side in (0, 1):
        no[side, 2] = {(a, c) for a in range(size) for c in range(7) if not hold(c, a, side)}

    def sign(p):
        i, j, c = p[0]//2, p[1]//2, p[2]
        if c % 2:
            return i if i == j else None
        return j if (c//2) % 2 else i
    return Machine((size, size, 7), no, sign)


def rails(n, arcs):
    """Two rulers and a latch without any legal square. Bar u has the marks a, k and a gap for each state, bar v has s, c, k
    and a gap. Any pair with a or s is free. Otherwise both bars must stand on marks k of one state or of an arc."""
    wide, long, arcs = 3*n-1, 4*n-1, set(arcs)
    fine = {(3*i+1, 4*j+2) for i in range(n) for j in range(n) if i == j or (i, j) in arcs}
    walls = {(x, y) for x in range(wide) for y in range(long) if x % 3 and y % 4 and (x, y) not in fine}
    hold = {(x, 0) for x in range(wide) if x % 3 == 2} | {(x, 1) for x in range(wide) if x % 3 != 1}
    lift = {(y, 2) for y in range(long) if y % 4 == 3} | {(y, 1) for y in range(long) if y % 4 != 2}

    def sign(p):
        i, j = p[0]//3, p[1]//4
        return (i, i if i == j else None, j)[p[2]]
    return Machine((wide, long, 3), {(0, 1): walls, (0, 2): hold, (1, 2): lift}, sign)


def turns(n):
    """One of the two holes for every pair of states, chosen like a round robin. Each ruler mark gets about half."""
    return [(i, (i+d) % n) for d in range(1, (n-1)//2+1) for i in range(n)]+[(i, i+n//2) for i in range(n//2) if n % 2 == 0]


def remember(m, optional):
    """optional[b] lists contacts (x, other, y, name) between place x of bar b and place y of another bar. Bar b gets one
    copy of its track for every subset of its list, with a closed place between two copies. In a copy the contacts of its
    subset are absent. No step leads from one copy to the next. Also returns the map from a pose to the absent names."""
    place = [s+1 for s in m.size]
    size = tuple((p << len(optional[b]))-1 for b, p in enumerate(place))
    no = {}
    for (i, j), bad in m.no.items():
        no[i, j] = {(x, y) for a, b in bad for x in range(a, size[i], place[i]) for y in range(b, size[j], place[j])}
    for b, contacts in enumerate(optional):
        for bit, (x, other, y, _) in enumerate(contacts):
            for copy in range(1 << len(contacts)):
                if not copy >> bit & 1:
                    for z in range(y, size[other], place[other]):
                        pair = (x+copy*place[b], z)
                        no.setdefault((min(b, other), max(b, other)), set()).add(pair if b < other else pair[::-1])
        wall = 1 if b == 0 else 0                               # a closed place meets every place of some other bar
        for x in range(place[b]-1, size[b], place[b]):
            for z in range(size[wall]):
                no.setdefault((min(b, wall), max(b, wall)), set()).add((x, z) if b < wall else (z, x))

    def shown(p):
        return frozenset(c[3] for b, contacts in enumerate(optional) for bit, c in enumerate(contacts)
                         if p[b]//place[b] >> bit & 1)
    return Machine(size, no, lambda p: m.sign(tuple(x % s for x, s in zip(p, place)))), shown


def plate(n):
    """All graphs on n labelled states in one machine of 2n + 1 bars without any removable post. Returns it with the map
    from a pose to its set of moves. Every answer is remembered by the left bar or by the top bar of its crossing."""
    arcs, cuts = turns(n), range(3, 3*n-1, 3)
    m = relay(relay(rulers(n, arcs), 1, cuts), 0, cuts)
    optional = [[] for _ in m.size]
    for i, j in arcs:
        d, x, y = (j-i) % n, 1+(i > 0), 1+(j > 0)               # places of the marks k on the two short bars
        on_left = d % 2 == 1 if 2*d != n else (n//2-1) % 2 == 0
        move = min(i, j), max(i, j)
        optional[i if on_left else n+j].append((x, n+j, y, move) if on_left else (y, i, x, move))
    return remember(m, optional)


def avenues(n):
    """Three bars for the complete puzzle. Bar u has an avenue k r l g for every pair i < j, with k near i and l near j.
    Bar v has a street r k g for every state. The latch has three places. State i is its street with all avenues i, j."""
    arcs = list(combinations(range(n), 2))
    long = 4*len(arcs)-1
    chips = {(4*e+2*end, 3*s+1) for e, arc in enumerate(arcs) for end in (0, 1) for s in range(n) if s != arc[end]}
    hold = {(a, 0) for a in range(long) if a % 4 == 3} | {(a, 1) for a in range(long) if a % 2}
    lift = {(a, 2) for a in range(3*n-1) if a % 3 == 2} | {(a, 1) for a in range(3*n-1) if a % 3 != 1}

    def sign(p):
        return p[1]//3 if p[2] == 2 else None if p[2] == 1 and p[0] % 4 == 2 else arcs[p[0]//4][0]
    return Machine((long, 3*n-1, 3), {(0, 1): chips, (0, 2): hold, (1, 2): lift}, sign)


def vault(n, bars=3):
    """Like plate, for any number of bars from 3 to n(n-1)/2 + 2. Each bar remembers at most ceil(n(n-1)/(2 bars)) answers."""
    arcs = list(combinations(range(n), 2))
    pieces, share = bars-2, -(-len(arcs)//bars)
    first = [len(arcs)*t//pieces for t in range(pieces+1)]
    m = relay(avenues(n), 0, [4*e for e in first[1:-1]])
    optional = [[] for _ in m.size]
    for t in range(pieces):
        for e in range(first[t], first[t+1]):
            x, y = (t > 0)+4*(e-first[t])+2, 3*arcs[e][1]+1     # mark l of the avenue, mark k of the street
            if e-first[t] < share:
                optional[t].append((x, pieces, y, arcs[e]))
            elif len(optional[pieces]) < share:
                optional[pieces].append((y, t, x, arcs[e]))
            else:
                optional[pieces+1].append((1, t, x, arcs[e]))
    return remember(m, optional)


# Keeping at least one of n bars in. A bar that is out stands on one of the places S, L, R. It is in at N.
# Two contacts do the work. R on a bar excludes L on the next bar and S on the next but one.

def arrows(p):
    """Names of the places of p bars in a row, from the outer stop inwards."""
    return [('S',)*(i > 1)+('L',)*(i > 0)+('R',)*(i < p-1)+('N',) for i in range(p)]


def contacts(names, first=0):
    """Forbidden place pairs inside a row whose bars are numbered from first on."""
    row = range(len(names))
    return {(first+i, first+j): {(names[i].index('R'), names[j].index(other))}
            for i in row for j, other in ((i+1, 'L'), (i+2, 'S')) if j in row}


def chain(n):
    """At least one of n >= 2 bars stays in. No other part is needed, and no bar has more than four places."""
    names = arrows(n)
    return Machine(tuple(map(len, names)), contacts(names), lambda p: tuple(int(a == len(t)-1) for a, t in zip(p, names)))


def arrow_board(n, edges):
    """The board with posts within each side, where each side is a chain. 2n bars with at most four places.
    sign names the state when the same single bar is in on both sides."""
    names, near_ = arrows(n), near(n, edges)
    last = [len(t)-1 for t in names]
    no = {**contacts(names), **contacts(names, n)}
    for i in range(n):
        for j in range(n):
            if not near_[i] >> j & 1:
                no.setdefault((i, n+j), set()).add((last[i], last[j]))
                if i < j:
                    for side in (0, n):
                        no.setdefault((side+i, side+j), set()).add((last[i], last[j]))

    def sign(p):
        on = [{i for i in range(n) if p[side+i] == last[i]} for side in (0, n)]
        return min(on[0]) if on[0] == on[1] and len(on[0]) == 1 else None
    return Machine(tuple(len(t) for t in names)*2, no, sign)


# Inputs with the two places 0 (out) and 1 (in) need hidden bars. A Gate lists the hidden bars only.
# tracks[h][a] is the input that must be in while bar h is at place a, or None.
# clash[g, h] with g < h lists the forbidden place pairs of two hidden bars.

def press(n):
    """At least one of n >= 3 two-place inputs stays in, with the least possible number ceil(2n/3) of hidden bars.
    They form two rows of arrows. Each bar has one more place E at the outer stop, and no two bars of different rows may
    both be at E. Beyond E the first bars have a place P. One input serves the places P of two bars."""
    shared = n//3
    rows = (n-shared+1)//2, (n-shared)//2
    names, clash = [], {}
    for size in rows:
        row = [('P',)*(i < shared)+('E',)+t for i, t in enumerate(arrows(size))]
        clash.update(contacts(row, len(names)))
        names += row
    for g in range(rows[0]):
        for h in range(rows[0], len(names)):
            clash[g, h] = {(names[g].index('E'), names[h].index('E'))}
    tracks = [tuple({'N': h, 'P': len(names)+h % rows[0]}.get(s) for s in t) for h, t in enumerate(names)]
    return Gate(n, tracks, clash)


def attach(gate):
    """The machine with the inputs as bars 0..n-1 and the hidden bars behind them."""
    n = gate.n
    no = {(n+g, n+h): set(bad) for (g, h), bad in gate.clash.items()}
    for h, track in enumerate(gate.tracks):
        for a, i in enumerate(track):
            if i is not None:
                no.setdefault((i, n+h), set()).add((0, a))
    return Machine((2,)*n+tuple(map(len, gate.tracks)), no, lambda p: p[:n])


def play(n, edges, start, goal, inner=False):
    """A shortest play on the crossing board and the number of shortest plays."""
    board = weave(n, edges, inner)
    a, z = (1 << start,)*2, (1 << goal,)*2
    far, ways, back, todo = {a: 0}, {a: 1}, {}, deque([a])
    while todo:
        s, t = p = todo.popleft()
        for side in (0, 1):
            for i in range(n):
                q = (s ^ 1 << i, t) if side == 0 else (s, t ^ 1 << i)
                if q not in board:
                    continue
                if q not in far:
                    far[q], ways[q], back[q] = far[p]+1, 0, (p, ('left', 'top')[side], i, q[side] >> i & 1)
                    todo.append(q)
                if far[q] == far[p]+1:
                    ways[q] += ways[p]
    if z not in far:
        return None
    out = []
    while z != a:
        z, side, i, in_ = back[z]
        out.append(f'{side} {i} {"in" if in_ else "out"}')
    return out[::-1], ways[(1 << goal,)*2]


def show(n, edges):
    nb = near(n, edges)
    lines = ['      top '+' '.join(map(str, range(n)))]
    for i in range(n):
        lines.append(f'   left {i} '+' '.join('.' if nb[i] >> j & 1 else '#' for j in range(n)))
    return '\n'.join(lines)


def main(words):
    words = words or ['5', '01', '12', '23', '34', '40']
    n, edges = int(words[0]), [(int(w[0]), int(w[1])) for w in words[1:]]
    print('A post # stands where two states are different and not joined. A dot is a free crossing.')
    print(show(n, edges))
    for inner in (False, True):
        answer = play(n, edges, 0, n-1, inner)
        print('with posts within each side' if inner else 'crossings only', len(weave(n, edges, inner)), 'settings.',
              'No play' if answer is None else f'{len(answer[0])} moves, {answer[1]} shortest plays: '+', '.join(answer[0]))


if __name__ == '__main__':
    main(sys.argv[1:])
