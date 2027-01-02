"""The smallest machines of three bars that no flat maze can copy, for research/small_houses.md.

small_houses() is the machine of the note as a Machine object of three_mazes.py. readings() splits a set of poses into
its finest stations and corridors, and search(a, b) tries every machine whose bars have a, b and 3 positions.

Run  python -B lab/small_houses.py  for the three faces and two shortest tours, or
python -B lab/small_houses.py --box 4 4  for the complete search of one box.
"""
from collections import deque
from itertools import product
import sys

if __package__:
    from .three_mazes import Machine, flood, planar, render, space, steps
else:
    from three_mazes import Machine, flood, planar, render, space, steps

PASSAGES = [(x, y, z) for x in (0, 2, 4) for y, z in ((1, 1), (2, 0), (2, 2))]
ROOMS = [(0, 0, 0), (0, 3, 0), (0, 3, 2), (0, 2, 1), (2, 2, 1), (4, 2, 1)]


def small_houses():
    """X may be odd only while Y is 0 or 3. Z is 1 when Y is 1 and not 1 when Y is 3. X and Z ignore each other.
    Stations 0, 1, 2 are the houses and 3, 4, 5 the wells. The nine paths are single poses."""
    xy = {(x, y) for x in range(5) for y in range(4) if x % 2 == 0 or y in (0, 3)}
    yz = {(y, z) for y in range(4) for z in range(3) if not (y == 1 and z != 1 or y == 3 and z == 1)}
    xz = set(product(range(5), range(3)))
    poses = space(xy, xz, yz)
    return Machine(xy, xz, yz, {i: frozenset(flood(p, poses-set(PASSAGES))) for i, p in enumerate(ROOMS)}, {'kind': 'small'})


def visit(machine, start, through):
    """A shortest list of poses from start that walks every path from end to end, or only stands in every path if
    through is false. Also the number of shortest lists."""
    poses, every = space(*machine[:3]), (1 << len(PASSAGES))-1
    name = {p: v for v, s in machine.stations.items() for p in s}
    bit = {p: 1 << i for i, p in enumerate(PASSAGES)}
    first = start, 0 if through else bit.get(start, 0), None
    far, ways, last, todo, ends = {first: 0}, {first: 1}, {}, deque([first]), []
    while todo and not (ends and far[todo[0]] > far[ends[0]]):
        now = p, seen, side = todo.popleft()
        if seen == every:
            ends.append(now)
            continue
        for q in steps(p):
            if q in bit:
                new = q, seen if through else seen | bit[q], name[p]
            elif q in poses:
                new = q, seen | bit[p] if p in bit and name[q] != side else seen, None
            else:
                continue
            if new not in far:
                far[new], ways[new], last[new] = far[now]+1, 0, now
                todo.append(new)
            if far[new] == far[now]+1:
                ways[new] += ways[now]
    if not ends:
        return None
    now, path = ends[0], [ends[0][0]]
    while now != first:
        now = last[now]
        path.append(now[0])
    return path[::-1], sum(ways[e] for e in ends)


def readings(poses):
    """The finest strict reading of every component that has one, as pairs (number of stations, list of corridors)."""
    poses, out = set(poses), []
    lead = {p: p for p in poses}

    def find(p):
        while lead[p] != p:
            lead[p] = lead[lead[p]]
            p = lead[p]
        return p
    links, covered, euler = [], set(), {}
    for x, y, z in poses:
        p = x, y, z
        near = [q for q in ((x+1, y, z), (x, y+1, z), (x, y, z+1)) if q in poses]
        links += [(p, q) for q in near]
        for i, a in enumerate(near):
            for b in near[:i]:
                far = a[0]+b[0]-x, a[1]+b[1]-y, a[2]+b[2]-z
                if far in poses:
                    covered |= {(p, a), (p, b), (a, far), (b, far)}
                    euler[p, a, b] = 1
                    for q in (a, b, far):
                        lead[find(q)] = find(p)
        if len(near) == 3 and all((x+i, y+j, z+k) in poses for i, j, k in product((0, 1), repeat=3)):
            euler[p, 'cube'] = -1
    # a cluster is a maximal set of poses linked by squares. Its Euler characteristic must be 1
    count = {}
    for p in poses:
        count[find(p)] = count.get(find(p), 0)+1
    for p, q in covered:
        count[find(p)] -= 1
    for key, d in euler.items():
        count[find(key[0])] += d
    free = [(find(p), find(q)) for p, q in links if (p, q) not in covered]
    near = {p: [] for p in count}
    for p, q in free:
        near[p].append(q)
        near[q].append(p)
    while near:
        todo = [next(iter(near))]
        piece = {}
        while todo:
            p = todo.pop()
            if p in near:
                piece[p] = near.pop(p)
                todo += piece[p]
        if any(count[p] != 1 or p in piece[p] for p in piece):
            continue
        todo = [p for p in piece if len(piece[p]) < 2]
        while todo:                                     # remove dead ends
            p = todo.pop()
            for q in piece.pop(p, ()):
                if q in piece:
                    piece[q].remove(p)
                    if len(piece[q]) == 1:
                        todo.append(q)
        group = {p: p for p in piece if len(piece[p]) > 2}

        def home(p):
            while group[p] != p:
                p = group[p]
            return p
        roads, clash = [], False
        for p in group:
            for q in piece[p]:
                before, now, short = p, q, True
                while now not in group:
                    after = list(piece[now])
                    after.remove(before)
                    before, now, short = now, after[0], False
                if p <= now:
                    roads.append((p, now, short))
        for p, q, short in roads:
            if short:
                clash |= home(p) == home(q)
                group[home(p)] = home(q)
        if not clash:
            out.append((len({home(p) for p in group}), [(home(p), home(q)) for p, q, short in roads if not short]))
    return out


def nonplanar(poses):
    """True if some choice of stations and corridors in the strict sense gives a graph that is not planar."""
    return any(len(roads) > 8 and not planar(roads) for _, roads in readings(poses))


class Table(dict):
    """Values of a function on bit masks, filled when needed."""

    def __init__(self, rule):
        self.rule = rule

    def __missing__(self, mask):
        self[mask] = value = self.rule(mask)
        return value


def search(a, b, only=None):
    """All machines with a, b and 3 positions. A layer is a set of pairs (x, y) stored as bits x+a*y.

    The layer at height z is R & (X_z x Y_z), and R may be taken to be the union of the three layers. Two counts are
    necessary for a nonplanar reading and cheap to test. There are at least four independent loops, and at least 18
    steps in no square. Everything that passes is decided by readings(). Return the number of sets R up to symmetry,
    the number of machines decided and the list of layers of the nonplanar ones."""
    cells = [(x, y) for y in range(b) for x in range(a)]
    right = sum(1 << i for i, (x, _) in enumerate(cells) if x+1 < a)

    def beside(s):
        return (s & right) << 1 | s >> 1 & right | s << a | s >> a

    def pieces(s):
        out = []
        while s:
            piece, old = s & -s, 0
            while piece != old:
                old, piece = piece, piece | beside(piece) & s
            out.append(piece)
            s &= ~piece
        return out

    def parts_of(s):
        across, up = s & s >> 1 & right, s & s >> a
        return across, up, across & across >> a
    euler = Table(lambda s: s.bit_count()-sum(t.bit_count() for t in parts_of(s)[:2])+parts_of(s)[2].bit_count())
    holes = Table(lambda s: len(pieces(s))-euler[s])
    edges = Table(lambda s: parts_of(s)[0] | parts_of(s)[1] << a*b)

    def uncovered(s):
        across, up, square = parts_of(s)
        return across & ~(square | square << a) | (up & ~(square | square << 1)) << a*b
    bare = Table(uncovered)
    alone = Table(lambda s: (s & ~beside(s)).bit_count())
    boxes = {sum(1 << i for i, (x, y) in enumerate(cells) if s >> x & 1 and t >> y & 1) for s in range(1 << a) for t in range(1 << b)}
    turns = []
    for f, g, h in product((0, 1), (0, 1), (0, 1) if a == b else (0,)):
        image = [(a-1-x if f else x, b-1-y if g else y) for x, y in cells]
        image = [1 << (q[1]+a*q[0] if h else q[0]+a*q[1]) for q in image]
        half = a*b//2
        turns.append((half, [sum(t for i, t in enumerate(image[:half]) if m >> i & 1) for m in range(1 << half)],
                      [sum(t for i, t in enumerate(image[half:]) if m >> i & 1) for m in range(1 << a*b-half)]))
    seen, classes, decided, found = bytearray(1 << a*b), 0, 0, []
    for r in range(1, 1 << a*b) if only is None else (only,):
        if seen[r]:
            continue
        for half, low, high in turns:
            seen[low[r & (1 << half)-1] | high[r >> half]] = 1
        classes += 1
        family = sorted({r & s for s in boxes})
        spare = [holes[s] for s in family]
        for mid in family:
            # the three layers have at most holes[mid] + sum(euler[layer & mid] + holes[layer] - 1) independent loops
            need = 6-holes[mid]
            gain = [euler[s & mid]+h for s, h in zip(family, spare)]
            top = max(gain)
            if 2*top < need:
                continue
            good = [(g, s, edges[s], (bare[s] & ~edges[mid]).bit_count()+alone[s & mid]) for g, s in zip(gain, family) if g+top >= need]
            for i, (g, s, e, k) in enumerate(good):
                for g2, s2, e2, k2 in good[i:]:
                    if g+g2 >= need and s | s2 | mid == r and k+k2+(bare[mid] & ~(e | e2)).bit_count() > 17:
                        decided += 1
                        layers = s, mid, s2
                        if nonplanar((x, y, z) for z in range(3) for i, (x, y) in enumerate(cells) if layers[z] >> i & 1):
                            found.append(layers)
    return classes, decided, found


def main(words):
    if words[:1] == ['--box']:
        a, b = int(words[1]), int(words[2])
        classes, decided, found = search(a, b)
        print(f'{a} x {b} x 3: {classes} classes, {decided} machines decided, {len(found)} nonplanar')
        return
    machine = small_houses()
    poses = space(*machine[:3])
    print(render(machine))
    print(len(poses), 'poses')
    for name, play in (('stand in all nine paths', visit(machine, (0, 1, 1), False)), ('walk all nine paths', visit(machine, (0, 2, 1), True))):
        path, ways = play
        print(f'{name}: {len(path)-1} steps, {ways} ways')
        print(' '.join(''.join(map(str, p)) for p in path))


if __name__ == '__main__':
    main(sys.argv[1:])
