"""Which boxes make a one-way move. Small exhaustive searches, one for each way around the theorem.

1. Loose cubes that the hand may take in both directions: every push can be taken back.
2. The hand holds one cube only and pushes the others in front of it.
3. Every loose cube falls.
4. A puzzle with a start and a goal at which play ends.
5. Latches that go in once and never come out.
"""
from itertools import combinations, permutations, product


def polyominoes(size):
    """Connected hollows of unit squares, up to shifts. The second axis points up."""
    shapes = {frozenset({(0, 0)})}
    for _ in range(size - 1):
        shapes = {s | {(x + a, y + b)} for s in shapes for x, y in s
                  for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1)) if (x + a, y + b) not in s}
    out = set()
    for s in shapes:
        mx, my = min(x for x, _ in s), min(y for _, y in s)
        out.add(frozenset((x - mx, y - my) for x, y in s))
    return sorted(out, key=sorted)


SIDES = ((1, 0), (-1, 0), (0, 1), (0, -1))


def reach(a, step):
    seen, todo = {a}, [a]
    while todo:
        for b in step(todo.pop()):
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return seen


def push(room, a, who, d):
    """Cube `who` is pushed by d and takes along the cubes in its way, and no others."""
    b = list(a)
    at = {c: i for i, c in enumerate(a)}
    i = who
    while i is not None:
        c = (a[i][0] + d[0], a[i][1] + d[1])
        if c not in room:
            return None
        b[i] = c
        i = at.get(c)
    return tuple(b)


def hollows(kind, limit):
    """First hollows with arrangements a, b such that b is reached from a and a is not reached from b."""
    found, count = [], 0
    for size in range(1, limit + 1):
        for room in polyominoes(size):
            for k in range(1, size + 1):
                count += 1
                every = list(permutations(sorted(room), k))

                def fall(a):
                    a = list(a)
                    moved = True
                    while moved:
                        moved = False
                        for i, (x, y) in enumerate(a):
                            if (x, y - 1) in room and (x, y - 1) not in a:
                                a[i] = (x, y - 1)
                                moved = True
                    return tuple(a)

                def step(a):
                    hands = (0,) if kind == "one cube in hand" else range(k)
                    for i in hands:
                        for d in SIDES:
                            b = push(room, a, i, d)
                            if b:
                                yield fall(b) if kind == "weight" else b
                start = [a for a in every if kind != "weight" or fall(a) == a]
                for a in start:
                    b = next((b for b in reach(a, step) if a not in reach(b, step)), None)
                    if b:
                        found.append((size, k, sorted(room), a, b))
                        break
        if found:
            break
    return found, count


def free_hand():
    found, count = hollows("free", 5)
    assert not found
    print(f"1. hand on every cube: {count} boxes with at most 5 places, every arrangement can be taken back")
    for kind in ("one cube in hand", "weight"):
        found, count = hollows(kind, 5)
        size = found[0][0]
        print(f"{2 if kind != 'weight' else 3}. {kind}: {len(found)} smallest boxes, {size} places.")
        for f in found:
            print(f"     hollow {f[2]}, cubes at {f[3]}, then {f[4]}, no way back")


# ---------------------------------------------------------------- start and goal
def arcs(n):
    return [(a, b) for a in range(n) for b in range(n) if a != b]


def plays(edges, s, g, k):
    """All solutions with at most k moves. Play ends at the goal."""
    done, now = set(), {(s,)}
    for _ in range(k + 1):
        done |= {w for w in now if w[-1] == g}
        now = {w + (b,) for w in now if w[-1] != g for a, b in edges if a == w[-1]}
    return done


def prefixes(edges, s, g, k):
    """All plays with at most k moves, also those that do not reach the goal."""
    out, now = {(s,)}, {(s,)}
    for _ in range(k):
        now = {w + (b,) for w in now if w[-1] != g for a, b in edges if a == w[-1]}
        out |= now
    return out


def goals():
    total = free = 0
    for n in (2, 3):
        pairs = list(combinations(range(n), 2))
        graphs = [{e for i, (a, b) in enumerate(pairs) if m >> i & 1 for e in ((a, b), (b, a))}
                  for m in range(1 << len(pairs))]
        for g in range(1, n):
            known = {frozenset(prefixes(e, 0, g, 4)) for e in graphs}
            for bits in range(1 << len(arcs(n))):
                edges = {e for i, e in enumerate(arcs(n)) if bits >> i & 1}
                here = {w[-1] for w in prefixes(edges, 0, g, n)}
                bad = any(a in here and a != g and b != g and (b, a) not in edges for a, b in edges)
                same = frozenset(prefixes(edges, 0, g, 4)) in known
                assert same == (not bad), (edges, g)
                total += 1
                free += same
    print(f"4. {total} puzzles with start, goal and 2 or 3 positions, play ends at the goal. {free} have the same"
          " plays as a reversible puzzle,\n   exactly those in which every one-way move that can be met leads"
          " to the goal")
    # solutions only, with more positions: the positions are the simple ways from the start
    checked = 0
    for n in (2, 3, 4):
        for bits in range(1 << len(arcs(n))):
            edges = {e for i, e in enumerate(arcs(n)) if bits >> i & 1}
            short, near = {0: 0}, [0]
            for p in near:
                for a, b in edges:
                    if a == p and b not in short:
                        short[b] = short[p] + 1
                        near.append(b)
            ways = {(0,)}
            new = ways
            while new:
                new = {w + (b,) for w in new for a, b in edges if a == w[-1] and b not in w}
                ways |= new
            undirected = {w: [] for w in ways}
            for w in ways:
                if len(w) > 1:
                    undirected[w].append(w[:-1])
                    undirected[w[:-1]].append(w)
            dist, near = {(0,): 0}, [(0,)]
            for w in near:
                for v in undirected[w]:
                    if v not in dist:
                        dist[v] = dist[w] + 1
                        near.append(v)
            for g in range(1, n):
                best = min((d for w, d in dist.items() if w[-1] == g), default=None)
                assert best == short.get(g)
                checked += 1
    print(f"   {checked} puzzles with 2 to 4 positions: the reversible puzzle whose positions are the ways from the"
          " start has the same shortest solution")


# ---------------------------------------------------------------- latches that are used once
def one_time():
    n, good, rings, most = 4, 0, 0, 0
    for bits in range(1 << len(arcs(n))):
        edges = {e for i, e in enumerate(arcs(n)) if bits >> i & 1}
        out = {p: {b for a, b in edges if a == p} for p in range(n)}
        full = {p: reach(p, lambda x: out[x]) for p in range(n)}
        if any(a in full[b] and (b, a) not in edges for a, b in edges):
            rings += 1
            continue
        # height: the most one-way moves on a way that starts here
        height = {p: 0 for p in range(n)}
        for _ in range(n + 1):
            for a, b in edges:
                height[a] = max(height[a], height[b] + ((b, a) not in edges))
        d = max(height.values())
        most = max(most, d)
        # state (latches in, position). A latch goes in with a move or alone.
        states = [(j, p) for p in range(n) for j in range(d - height[p] + 1)]
        ready = {p: (d - height[p], p) for p in range(n)}

        def step(s):
            j, p = s
            for q in out[p]:
                if (q, p) in edges and (j, q) in states:
                    yield (j, q), 1
                if (j + 1, q) in states:
                    yield (j + 1, q), 1
            if (j + 1, p) in states:
                yield (j + 1, p), 0
        near = {s: [t for t, c in step(s) if c == 0] for s in states}
        far = {s: [t for t, c in step(s) if c == 1] for s in states}
        for p in range(n):
            now, way = reach(ready[p], lambda s: near[s]), {p}
            for k in range(6):
                assert {q for q in range(n) if ready[q] in now} == way, (edges, p, k)
                now = {u for s in now for t in far[s] for u in reach(t, lambda s: near[s])}
                way = {r for q in way for r in out[q]}
        good += 1
    print(f"5. {1 << len(arcs(n))} puzzles on four named positions. {rings} have a one-way move on a way back to its"
          f" start, and no number\n   of one-time latches is enough. For the other {good} the most one-way moves on a"
          f" way (at most {most}) is enough, 0 to 5 moves")


if __name__ == "__main__":
    free_hand()
    goals()
    one_time()
    print("all checks passed")
