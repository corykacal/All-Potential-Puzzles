"""One handle and one hidden dial for each piece.

A puzzle is a list of pieces.  A piece is a list of moves, one for each loop of the handle.  A move is
a tuple m with m[c] the next state of the piece, or None when the move is blocked in the state c.

machine(pieces)       the machine with two places on every loop and two on every passage
track_machine(...)    the machine whose dials are single tracks: a ring or a Y for every piece
check(machine, ...)   floods all poses and compares them with the puzzle, without using the proof

python -B lab/one_handle.py            the sizes for the cubes, and the small example
python -B lab/one_handle.py --search   looks for examples with three dials
"""
from collections import deque
from itertools import combinations, product
import random
import sys

BASE = ("base",)


# ---------------------------------------------------------------- the puzzle

def follow(pieces, state, s):
    """The state after move s, or None when some piece is blocked."""
    new = tuple(p[s][c] for p, c in zip(pieces, state))
    return None if None in new else new


def undo(move):
    back = [None] * len(move)
    for c, d in enumerate(move):
        if d is not None:
            back[d] = c
    return tuple(back)


def arcs(pieces):
    """All moves of the puzzle from all states: (state, loop, next state)."""
    for x in product(*(range(len(p[0])) for p in pieces)):
        for s in range(len(pieces[0])):
            y = follow(pieces, x, s)
            if y is not None:
                yield x, s, y


def distances(pieces, start):
    """Least numbers of rounds from start, with the last round of a shortest solution."""
    both = [[m for m in p] + [undo(m) for m in p] for p in pieces]
    k = len(pieces[0])
    dist, last, queue = {start: 0}, {start: None}, deque([start])
    while queue:
        x = queue.popleft()
        for s in range(2 * k):
            y = follow(both, x, s)
            if y is not None and y not in dist:
                dist[y] = dist[x] + 1
                last[y] = (x, s % k, 1 if s < k else -1)
                queue.append(y)
    return dist, last


def solution(pieces, start, goal):
    _, last = distances(pieces, start)
    out = []
    while last[goal] is not None:
        goal, s, sign = last[goal]
        out.append((s, sign))
    return out[::-1]


# ---------------------------------------------------------------- machines

class Machine:
    """near[i] lists the steps of part i, allowed[h][i] the places of dial i while the handle is at
    h.  Part -1 is the handle.  rest[i][c] is the place that shows the state c at the base."""

    def __init__(self, handle, dials, allowed, rest, middle):
        self.handle, self.dials = handle, dials
        self.allowed, self.rest, self.middle = allowed, rest, middle

    def sizes(self):
        return len(self.handle), [len(d) for d in self.dials]


def graph(edges, places=()):
    near = {v: set() for v in places}
    for a, b in edges:
        near.setdefault(a, set()).add(b)
        near.setdefault(b, set()).add(a)
    return near


def machine(pieces, stay=True):
    """Two places on every loop.  With stay, a state that a move leaves alone gets no passage."""
    loops = range(len(pieces[0]))
    handle = graph([e for s in loops for e in
                    ((BASE, ("one", s)), (("one", s), ("two", s)), (("two", s), BASE))], [BASE])
    dials, rest = [], []
    allowed = {h: [set() for _ in pieces] for h in handle}
    for i, piece in enumerate(pieces):
        states = range(len(piece[0]))
        rest.append([("at", c) for c in states])
        edges = []
        allowed[BASE][i] |= set(rest[i])
        for s in loops:
            allowed[("two", s)][i] |= set(rest[i])
            for c in states:
                d = piece[s][c]
                if d is None:
                    continue
                if stay and d == c:
                    allowed[("one", s)][i].add(("at", c))
                    continue
                a, b = ("out", s, c), ("into", s, c)
                edges += [(("at", c), a), (a, b), (b, ("at", d))]
                allowed[BASE][i].add(a)
                allowed[("one", s)][i] |= {a, b}
                allowed[("two", s)][i].add(b)
        dials.append(graph(edges, rest[i]))
    middle = {(("one", s), ("two", s)): s for s in loops}
    return Machine(handle, dials, allowed, rest, middle)


def ring_track(n):
    """A ring of 2n+1 places for a counter with n states."""
    size = 2 * n + 1
    near = graph([(k, (k + 1) % size) for k in range(size)])

    def sweeps(move):
        turn = move[0]
        assert all(move[c] == (c + turn) % n for c in range(n)), "not a rotation"
        token, out = [2 * c for c in range(n)], []
        for _ in range(turn * size):
            k = next(c for c in range(n) if (token[(c + 1) % n] - token[c]) % size == 3 or n == 1)
            path = [token[k], (token[k] + 1) % size]
            out.append((k, path))
            token[k] = path[-1]
        return out
    return near, [2 * c for c in range(n)], sweeps


def fork_track(n):
    """A Y with arms of 2n, 2n-2 and 2 places and a centre.  It serves every partial permutation."""
    near = graph([(("A", 1), 0), (("B", 1), 0), (("C", 1), 0), (("C", 1), ("C", 2))] +
                 [(("A", k), ("A", k + 1)) for k in range(1, 2 * n)] +
                 [(("B", k), ("B", k + 1)) for k in range(1, 2 * n - 2)], [0])
    if n == 1:
        near.pop(("B", 1)), near[0].discard(("B", 1))
    spot = [("A", 2 * n - 2 * c) for c in range(n)]

    def arm(a, k):
        return [(a, j) for j in range(1, k + 1)]

    def sweeps(move):
        # the tokens that are not blocked, from the far end of arm A to the centre
        order = [c for c in range(n) if move[c] is not None]
        place, out = {c: spot[c] for c in order}, []

        def go(c, a, k):
            b, j = place[c]
            path = arm(b, j)[::-1] + [0] + arm(a, k) if a != b else \
                [(a, t) for t in (range(j, k + 1) if k >= j else range(j, k - 1, -1))]
            # before every way comes a pause, so that two ways never mix
            out.extend((None, (c, path)))
            place[c] = (a, k)
        for end in range(len(order)):
            # bring the token that belongs at the far end next, all others wait in B and C
            want = min(order[end:], key=lambda c: move[c])
            k = order.index(want)
            waiting = []
            for c in reversed(order[k + 1:]):
                go(c, "B", 2 * n - 2 - 2 * len(waiting))
                waiting.append(c)
            go(want, "C", 2)
            for c in reversed(order[end:k]):
                go(c, "B", 2 * n - 2 - 2 * len(waiting))
                waiting.append(c)
            go(want, "A", 2 * n - 2 * move[want])
            order = order[:end] + [want] + [c for c in order[end:] if c != want]
            # the others come back to places that are free for all later moves
            free = [2 * n - 2 * j for j in range(move[want] + 1, n)]
            for j, c in enumerate(reversed(waiting)):
                go(c, "A", free[j])
        return out + [None]
    return near, spot, sweeps


def track_machine(pieces, tracks):
    """Every dial is one track.  Its states are tokens that slide one after the other."""
    edges, middle = [], {}
    plans = []
    for (near, spot, sweeps), piece in zip(tracks, pieces):
        plans.append([sweeps(m) for m in piece])
    loops = range(len(pieces[0]))
    lengths = [max(2, max(len(plan[s]) for plan in plans)) for s in loops]
    allowed = {BASE: [set(spot) for _, spot, _ in tracks]}
    for s in loops:
        ring = [BASE] + [(s, k) for k in range(lengths[s])] + [BASE]
        edges += list(zip(ring, ring[1:]))
        middle[((s, lengths[s] - 1), BASE)] = s
        for k in range(lengths[s]):
            allowed[(s, k)] = []
        for (near, spot, _), piece, plan in zip(tracks, pieces, plans):
            place = {c: spot[c] for c in range(len(spot)) if piece[s][c] is not None}
            for k in range(lengths[s]):
                if k < len(plan[s]) and plan[s][k] is not None:
                    c, path = plan[s][k]
                    assert path[0] == place[c]
                    allowed[(s, k)].append(set(path) | {v for d, v in place.items() if d != c})
                    place[c] = path[-1]
                else:
                    allowed[(s, k)].append(set(place.values()))
            assert all(place[c] == spot[piece[s][c]] for c in place)
    return Machine(graph(edges, [BASE]), [t[0] for t in tracks], allowed,
                   [t[1] for t in tracks], middle)


# ---------------------------------------------------------------- an independent check

def poses(m):
    for h in m.handle:
        for d in product(*m.allowed[h]):
            yield (h,) + d


def steps(m, q):
    for h in m.handle[q[0]]:
        if all(d in a for d, a in zip(q[1:], m.allowed[h])):
            yield (h,) + q[1:]
    for i, d in enumerate(q[1:]):
        for e in m.dials[i][d]:
            if e in m.allowed[q[0]][i]:
                yield q[:i + 1] + (e,) + q[i + 2:]


def rank2(rows):
    pivots = {}
    for r in rows:
        while r:
            b = r.bit_length() - 1
            if b not in pivots:
                pivots[b] = r
                break
            r ^= pivots[b]
    return len(pivots)


def check(m, pieces, loops=True):
    """Flood the machine and compare it with the puzzle.  Returns (poses, loops)."""
    base = {}
    for x in product(*(range(len(r)) for r in m.rest)):
        base[(BASE,) + tuple(r[c] for r, c in zip(m.rest, x))] = x
    want = {}
    for x, s, y in arcs(pieces):
        want.setdefault(x, set()).add(y)
        want.setdefault(y, set()).add(x)
    shown, seen = {}, set()
    for q, x in base.items():
        # all poses that can be reached with the handle at the base
        todo, part = [q], {q}
        while todo:
            for r in steps(m, todo.pop()):
                if r[0] == BASE and r not in part:
                    part.add(r)
                    todo.append(r)
        assert sum(r in base for r in part) == 1, "two states are joined at the base"
        for r in part:
            assert r not in shown
            shown[r] = x
    # rounds: leave the base, run around, come back
    for x in set(base.values()):
        dist = {q: 0 for q in base if base[q] == x}
        queue = deque(dist)
        while queue:
            q = queue.popleft()
            for r in steps(m, q):
                cost = (q[0], r[0]) in m.middle or (r[0], q[0]) in m.middle
                if dist.get(r, 10**9) > dist[q] + cost:
                    dist[r] = dist[q] + cost
                    (queue.append if cost else queue.appendleft)(r)
        seen |= set(dist)
        plain, _ = distances(pieces, x)
        assert {shown[q]: dist[q] for q in dist if q in base} == plain, "wrong distances"
    if not loops:
        return len(seen), None
    # independent closed plays, with squares of two independent steps filled in
    allq = {q: k for k, q in enumerate(sorted(seen, key=repr))}
    edge = {}
    for q in allq:
        for r in steps(m, q):
            e = (min(allq[q], allq[r]), max(allq[q], allq[r]))
            edge.setdefault(e, len(edge))
    names = list(allq)
    rows = []
    for q in allq:
        out = list(steps(m, q))
        for r, t in combinations(out, 2):
            diff = [[i for i in range(len(q)) if q[i] != w[i]][0] for w in (r, t)]
            if diff[0] == diff[1]:
                continue
            u = tuple(t[i] if i == diff[1] else r[i] for i in range(len(q)))
            if u in allq and allq[q] == min(allq[z] for z in (q, r, t, u)):
                row = 0
                for a, b in ((q, r), (r, u), (u, t), (t, q)):
                    row ^= 1 << edge[(min(allq[a], allq[b]), max(allq[a], allq[b]))]
                rows.append(row)

    def parts(vertices, pairs):
        up = {v: v for v in vertices}

        def find(v):
            while up[v] != v:
                up[v] = up[up[v]]
                v = up[v]
            return v
        for a, b in pairs:
            up[find(a)] = find(b)
        return sum(up[v] == v for v in up)
    independent = len(edge) - len(allq) + parts(range(len(names)), edge) - rank2(rows)
    a = list(arcs(pieces))
    states = list(product(*(range(len(p[0])) for p in pieces)))
    assert independent == len(a) - len(states) + parts(states, [(x, y) for x, _, y in a]), "loops"
    return len(seen), independent


# ---------------------------------------------------------------- two loops and dials with two states

def two_loops(pieces):
    """The same puzzle with two loops.  Loop 0 turns a pointer on all dials, loop 1 makes the move at
    the pointer.  The state c with the pointer at s has the number c * loops + s."""
    k = len(pieces[0])
    out = []
    for p in pieces:
        n = len(p[0])
        turn = tuple(c * k + s + 1 if s + 1 < k else None for c in range(n) for s in range(k))
        act = tuple(None if p[s][c] is None else p[s][c] * k + s for c in range(n) for s in range(k))
        out.append((turn, act))
    return out


def two_states(pieces):
    """The same puzzle with dials of two states.  One dial for every state of every piece, one for
    every stage of every move and one for rest.  A move of N pieces becomes N+1 rounds."""
    names = [("state", i, c) for i, p in enumerate(pieces) for c in range(len(p[0]))]
    k, n = len(pieces[0]), len(pieces)
    names += ["rest"] + [("stage", s, i) for s in range(k) for i in range(1, n + 1)]
    small = []
    for s in range(k):
        for i, p in enumerate(pieces):
            for c, d in enumerate(p[s]):
                if d is None:
                    continue
                before = "rest" if i == 0 else ("stage", s, i)
                change = {before: (None, 0), ("stage", s, i + 1): (1, None)}
                change.update({("state", i, c): (None, 1)} if c == d else
                              {("state", i, c): (None, 0), ("state", i, d): (1, None)})
                small.append(change)
        small.append({("stage", s, n): (None, 0), "rest": (1, None)})
    dials = [tuple(change.get(a, (0, 1)) for change in small) for a in names]

    def show(x):
        one = {("state", i, c) for i, c in enumerate(x)} | {"rest"}
        return tuple(int(a in one) for a in names)
    return dials, show


# ---------------------------------------------------------------- the cubes

def cube(kind, faces, corner=None):
    """States and moves of one piece: the places of a marked sticker of a corner or an edge."""
    signs = (-1, 0, 1)
    places = [(v, n) for v in product(signs, repeat=3) if sum(map(abs, v)) == kind
              for n in ((a, v[a]) for a in range(3)) if n[1]]
    places = [(v, n) for v, n in places if v != corner]
    name = {q: k for k, q in enumerate(places)}

    def turn(v, axis):
        a, b = [(1, 2), (2, 0), (0, 1)][axis]
        w = list(v)
        w[a], w[b] = -v[b], v[a]
        return tuple(w)
    moves = []
    for axis, side in faces:
        move = []
        for v, (a, e) in places:
            if v[axis] != side:
                move.append(name[v, (a, e)])
                continue
            n = tuple(e if k == a else 0 for k in range(3))
            w, n = turn(v, axis), turn(n, axis)
            a = next(k for k in range(3) if n[k])
            move.append(name[w, (a, n[a])])
        moves.append(tuple(move))
    return moves


def cube_sizes():
    six = [(a, e) for a in range(3) for e in (-1, 1)]
    three = [(a, 1) for a in range(3)]
    corner, edge = cube(3, six), cube(2, six)
    small = cube(3, three, (-1, -1, -1))
    out = {}
    for title, parts in (("3x3x3", [(corner, 8), (edge, 12)]), ("2x2x2, one corner held", [(small, 7)]),
                         ("2x2x2, free", [(corner, 8)])):
        row = []
        for piece, count in parts:
            handle, dial = machine([piece]).sizes()
            _, plain = machine([piece], stay=False).sizes()
            n = len(piece[0])
            row.append((count, n, dial[0], plain[0], 4 * n + 1))
        out[title] = (handle, row)
    return out


# ---------------------------------------------------------------- the small example

# Dial by dial the loops left and right.  States are counted from 0 here and from 1 in the note.
EXAMPLE = [((1, 0, 2), (1, None, 0)), ((None, 0, 2), (2, 0, None)), ((2, None, 1), (2, 1, 0))]
START, GOAL = (0, 0, 0), (1, 1, 2)


def shortest_count(pieces, start, goal):
    """The number of shortest solutions."""
    both = [[m for m in p] + [undo(m) for m in p] for p in pieces]
    dist, _ = distances(pieces, start)
    count = {start: 1}
    for x in sorted(dist, key=dist.get):
        for s in range(len(both[0])):
            y = follow(both, x, s)
            if y is not None and dist[y] == dist[x] + 1:
                count[y] = count.get(y, 0) + count[x]
    return count[goal]


def search(seed, tries, want=10):
    """Three dials with three states and two loops, with blocked moves."""
    rng = random.Random(seed)
    maps = [m for m in product((None, 0, 1, 2), repeat=3)
            if len([c for c in m if c is not None]) == len({c for c in m if c is not None}) >= 2]
    best = []
    for _ in range(tries):
        pieces = [(rng.choice(maps), rng.choice(maps)) for _ in range(3)]
        dist, _ = distances(pieces, (0, 0, 0))
        far = max(dist.values())
        if far < want:
            continue
        for goal in [x for x in dist if dist[x] >= want]:
            one = [distances([p], (0,))[0][(g,)] for p, g in zip(pieces, goal)]
            two = [distances([pieces[i] for i in t], (0, 0))[0][tuple(goal[i] for i in t)]
                   for t in combinations(range(3), 2)]
            best.append((dist[goal] - 2 * max(two), -max(two), dist[goal], one, two, pieces, goal))
    best.sort(key=lambda b: b[:2], reverse=True)
    return best


def main():
    if "--search" in sys.argv:
        for b in search(int(sys.argv[-1]) if sys.argv[-1].isdigit() else 1, 60000)[:8]:
            print(b)
        return
    for title, (handle, row) in cube_sizes().items():
        print(title, "| handle", handle, "places")
        for count, n, size, plain, fork in row:
            print(f"   {count} dials with {n} states: {size} places each, {plain} with a passage for "
                  f"every state, {fork} on a Y")
        print("   places on all dials:", sum(r[0] * r[2] for r in row))
    print("example: start", START, "goal", GOAL, "reachable states", len(distances(EXAMPLE, START)[0]))
    for size in (1, 2, 3):
        for t in combinations(range(3), size):
            way = solution([EXAMPLE[i] for i in t], tuple(START[i] for i in t),
                           tuple(GOAL[i] for i in t))
            print("   dials", [i + 1 for i in t], "need", len(way), "rounds:",
                  " ".join(("left", "right")[s] + ("" if e > 0 else " back") for s, e in way))


if __name__ == "__main__":
    main()
