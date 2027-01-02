"""What a blocked push teaches about a closed box. Companion of
research/observation/learning_the_layout.md.

A box has states 0..n-1. `go[m][s]` is the state after push m, or None when the push is blocked.
`see[s]` is what shows from outside. `back[m]` is the push that takes push m back.

Run `python -B lab/learn_layout.py` for the tables of the note.
"""
import itertools
import random
from collections import deque


# ---------------------------------------------------------------- boxes

def is_reversible(go, back):
    return all(t is None or go[back[m]][t] == s for m, row in enumerate(go) for s, t in enumerate(row))


def partial_injections(n, own_inverse=False):
    """All ways in which one push can act on n states, no two states going to the same place."""
    for row in itertools.product([None] + list(range(n)), repeat=n):
        used = [t for t in row if t is not None]
        if len(set(used)) == len(used):
            if not own_inverse or all(t is None or row[t] == s for s, t in enumerate(row)):
                yield row


def inverse(row):
    out = [None] * len(row)
    for s, t in enumerate(row):
        if t is not None:
            out[t] = s
    return tuple(out)


def patterns(n):
    """Looks of n states up to renaming."""
    def grow(p, k):
        if len(p) == n:
            yield tuple(p)
            return
        for c in range(k + 1):
            yield from grow(p + [c], max(k, c + 1))
    yield from grow([], 0)


def all_boxes(n, back, looks=2):
    """Every reversible box with exactly n states for the pairing `back` and the given looks."""
    free = [m for m in range(len(back)) if m <= back[m]]
    choices = [list(partial_injections(n, back[m] == m)) for m in free]
    for picks in itertools.product(*choices):
        go = [None] * len(back)
        for m, row in zip(free, picks):
            go[m] = row
            go[back[m]] = row if back[m] == m else inverse(row)
        for see in itertools.product(range(looks), repeat=n):
            yield tuple(go), see


def random_box(n, back, looks=2, density=0.7, rng=random):
    go = [None] * len(back)
    for m in range(len(back)):
        if go[m] is None:
            p = list(range(n))
            rng.shuffle(p)
            if back[m] == m:
                row = [None] * n
                for a, b in zip(p[::2], p[1::2]):
                    if rng.random() < density:
                        row[a], row[b] = b, a
            else:
                row = [t if rng.random() < density else None for t in p]
            go[m], go[back[m]] = tuple(row), tuple(row) if back[m] == m else inverse(row)
    return tuple(go), tuple(rng.randrange(looks) for _ in range(n))


# ---------------------------------------------------------------- two boxes side by side

def pair_step(one, two, feel, m, p):
    """The next pair of states, or None when the answers differ."""
    (g, a), (h, b) = one, two
    s, t = p
    x, y = g[m][s], h[m][t]
    if feel and (x is None) != (y is None):
        return None
    s, t = s if x is None else x, t if y is None else y
    return (s, t) if a[s] == b[t] else None


def pair_graph(one, two, feel):
    d = len(one[0])
    return {(s, t): [pair_step(one, two, feel, m, (s, t)) for m in range(d)]
            for s in range(len(one[1])) for t in range(len(two[1])) if one[1][s] == two[1][t]}


def separable(graph):
    """Distance to the first difference for every pair that can be told apart."""
    into = {}
    dist, queue = {}, deque()
    for v, outs in graph.items():
        for w in outs:
            into.setdefault(w, []).append(v)
    for v in into.get(None, []):
        if v not in dist:
            dist[v] = 1
            queue.append(v)
    while queue:
        w = queue.popleft()
        for v in into.get(w, []):
            if v not in dist:
                dist[v] = dist[w] + 1
                queue.append(v)
    return dist


def most_ways_in(graph):
    count = {}
    for outs in graph.values():
        for w in outs:
            if w is not None:
                count[w] = count.get(w, 0) + 1
    return max(count.values(), default=0)


def mean_time(graph, dist):
    """Average number of random pushes until the first difference, by elimination."""
    names = sorted(dist)
    index = {v: i for i, v in enumerate(names)}
    k = len(names)
    rows = []
    for v in names:
        outs = graph[v]
        row = [0.0] * (k + 1)
        row[index[v]] += 1
        row[k] = 1.0
        for w in outs:
            if w is not None:
                row[index[w]] -= 1 / len(outs)
        rows.append(row)
    for c in range(k):
        p = max(range(c, k), key=lambda r: abs(rows[r][c]))
        rows[c], rows[p] = rows[p], rows[c]
        for r in range(k):
            if r != c and rows[r][c]:
                f = rows[r][c] / rows[c][c]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[c])]
    return {v: rows[i][k] / rows[i][i] for v, i in index.items()}


# ---------------------------------------------------------------- shortest lists

def shortest_list(family, feel, limit=2_000_000):
    """Shortest list after which every pair of the family has shown a difference or is alike for
    ever. `family` is a list of (one, two, pairs). Returns (length, list) or None at the limit."""
    nodes, number, table = [], {}, []
    for one, two, pairs in family:
        graph = pair_graph(one, two, feel)
        dist = separable(graph)
        base = len(table)
        names = {v: base + i for i, v in enumerate(sorted(dist))}
        for v in sorted(dist):
            table.append([names.get(w, -1) if w is not None else -1 for w in graph[v]])
        nodes += [names[v] for v in pairs if v in names]
    # pairs that behave in the same way need only one copy
    label = [0] * len(table)
    while True:
        keys = [tuple(-1 if w < 0 else label[w] for w in row) for row in table]
        ids = {}
        new = [ids.setdefault(k, len(ids)) for k in keys]
        if len(set(new)) == len(set(label)):
            break
        label = new
    small = {}
    for i, row in enumerate(table):
        small[label[i]] = [-1 if w < 0 else label[w] for w in row]
    start = frozenset(label[v] for v in nodes)
    if not start:
        return 0, []
    d = len(table[0])
    seen, queue = {start: None}, deque([start])
    while queue:
        now = queue.popleft()
        for m in range(d):
            new = frozenset(small[v][m] for v in now) - {-1}
            if new not in seen:
                seen[new] = (now, m)
                if not new:
                    out = []
                    while seen[new] is not None:
                        new, m = seen[new]
                        out.append(m)
                    return len(out), out[::-1]
                if len(seen) > limit:
                    return None
                queue.append(new)
    return None


def universal_family(n, back):
    boxes = list(all_boxes(n, back))
    return [(one, two, [(s, t) for s in range(n) for t in range(n)])
            for one, two in itertools.combinations_with_replacement(boxes, 2)]


# ---------------------------------------------------------------- the maze of doors

LEFT, RIGHT, DOOR = 0, 1, 2


def door_maze(doors, turned):
    """The box of the lower bound for silent blocks. `doors` lists the right end, -1 or 1, of each
    corridor. The switch has two sides. In the start room and in each closet LEFT and RIGHT set
    the switch. `turned` exchanges the two in the start room only. The lamp is at the far end of the
    last corridor and shines when the switch is on side 1."""
    n = len(doors)
    places = ['start'] + [(i, a) for i in range(n + 1) for a in (-1, 0, 1)] + [('closet', i) for i in range(n)]
    door = {'start': (0, 0), (0, 0): 'start'}
    for i, x in enumerate(doors):
        door[(i, x)], door[(i + 1, 0)] = (i + 1, 0), (i, x)
        door[(i, -x)], door[('closet', i)] = ('closet', i), (i, -x)
    states = [(p, side) for p in places for side in (0, 1)]
    number = {s: k for k, s in enumerate(states)}
    go = [[None] * len(states) for _ in range(3)]
    for (p, side), k in number.items():
        if p in door:
            go[DOOR][k] = number[door[p], side]
        if p == 'start' or p[0] == 'closet':
            up, down = (LEFT, RIGHT) if p == 'start' and turned else (RIGHT, LEFT)
            go[up if side == 0 else down][k] = number[p, 1 - side]
        else:
            i, a = p
            if a < 1:
                go[RIGHT][k] = number[(i, a + 1), side]
            if a > -1:
                go[LEFT][k] = number[(i, a - 1), side]
    see = tuple(int(s == ((n, 1), 1)) for s in states)
    return (tuple(map(tuple, go)), see), number['start', 0]


def maze_family(n):
    out = []
    for doors in itertools.product((-1, 1), repeat=n):
        one, s = door_maze(doors, False)
        two, t = door_maze(doors, True)
        out.append((one, two, [(s, t)]))
    return out


def short_way(doors):
    return [RIGHT, DOOR] + [q for x in doors for q in (RIGHT if x == 1 else LEFT, DOOR)] + [RIGHT]


def differs(one, two, s, t, pushes, feel):
    p = (s, t)
    for m in pushes:
        p = pair_step(one, two, feel, m, p)
        if p is None:
            return True
    return False


def telling_words(box):
    """For any two states of one box a shortest list that shows a difference with silent blocks."""
    graph = pair_graph(box, box, False)
    dist = separable(graph)
    words = {}
    for v in dist:
        p, word = v, []
        while p is not None:
            m = min(range(len(graph[p])), key=lambda q: -1 if graph[p][q] is None else dist.get(graph[p][q], 10 ** 9))
            word.append(m)
            p = graph[p][m]
        words[v] = word
    return words


def pushes_to_check(plan, box, p, longest, rng, limit=10 ** 7):
    """Silent blocks. The player has a plan of the box and wants to know whether it is right. He
    makes a random number of random pushes, looks up where he would be now, picks another state and
    plays the list that tells the two apart. Returns the number of pushes until the box disagrees
    with the plan or the plan and the present state are right."""
    words = telling_words(plan)
    graph = pair_graph(plan, box, False)
    bad = separable(graph)
    n, d, count = len(plan[1]), len(plan[0]), 0
    while p in bad and count < limit:
        todo = [rng.randrange(d) for _ in range(rng.randrange(longest))]
        for m in todo:
            count += 1
            p = graph[p][m]
            if p is None:
                return count
        for m in words.get((p[0], rng.randrange(n)), []):
            count += 1
            p = graph[p][m]
            if p is None:
                return count
    return count


# ---------------------------------------------------------------- the staircase

def staircase(right):
    """States 0..len(right). The right push climbs, every other push drops to the bottom."""
    n = len(right)
    d = max(right, default=0) + 1
    return lambda d: [[s + 1 if s < n and right[s] == m else 0 for s in range(n + 1)] for m in range(d)]


def staircase_shortest(n, d):
    """Shortest list that lights the lamp at the top of every staircase with n steps."""
    words = list(itertools.product(range(d), repeat=n))
    tables = [staircase(w)(d) for w in words]
    start = tuple([0] * len(words))
    seen, queue = {start}, deque([(start, 0)])
    while queue:
        now, k = queue.popleft()
        for m in range(d):
            new = tuple(n if s == n else t[m][s] for s, t in zip(now, tables))
            if all(s == n for s in new):
                return k + 1
            if new not in seen:
                seen.add(new)
                queue.append((new, k + 1))


# ---------------------------------------------------------------- tables

def main():
    print('Ways into a pair and mean time to the first difference, feel, random pairs of boxes')
    rng = random.Random(1)
    for n, back in [(3, (1, 0)), (4, (1, 0, 2)), (5, (1, 0, 3, 2)), (6, (1, 0, 2))]:
        d, worst, ways = len(back), 0, 0
        for _ in range(150):
            one = random_box(n, back, 1 + rng.randrange(2), rng=rng)
            two = one if rng.random() < .3 else random_box(n, back, 1 + rng.randrange(2), rng=rng)
            g = pair_graph(one, two, True)
            ways = max(ways, most_ways_in(g))
            dist = separable(g)
            if dist:
                worst = max(worst, max(mean_time(g, dist).values()))
        print(f'  N={n} d={d}: ways in {ways} (bound {d}), time {worst:.1f} (bound {(2*n-1)*n*n*d})')
    print('Shortest list that settles every pair of boxes with exactly N states and two looks')
    for n, back in [(2, (1, 0)), (2, (0, 1)), (2, (1, 0, 2)), (2, (0, 1, 2)), (3, (1, 0))]:
        fam = universal_family(n, back)
        for feel in (True, False):
            r = shortest_list(fam, feel, 300_000)
            print(f'  N={n} back={back} {"feel" if feel else "hush"}:', r and r[0])
    print('Maze of doors: shortest list for all 2^n mazes')
    for n in range(0, 4):
        for feel in (True, False):
            r = shortest_list(maze_family(n), feel, 1_500_000)
            print(f'  n={n} {"feel" if feel else "hush"}:', r and r[0])
    print('Silent maze of doors, the doors are known: mean pushes until the turned switch is found out')
    for n in range(0, 9):
        runs = []
        for _ in range(40):
            doors = tuple(rng.choice((-1, 1)) for _ in range(n))
            plan, s = door_maze(doors, False)
            runs.append(pushes_to_check(plan, door_maze(doors, True)[0], (s, s), 8 * (n + 1) ** 2, rng))
        print(f'  n={n}: {sum(runs) / len(runs):.0f}')
    print('Staircase with n steps and d pushes: shortest list for all d^n of them')
    for n, d in [(1, 2), (2, 2), (3, 2), (4, 2), (2, 3), (1, 4)]:
        print(f'  n={n} d={d}: {staircase_shortest(n, d)}  lower bound {d**n + n - 1}')


if __name__ == '__main__':
    main()
