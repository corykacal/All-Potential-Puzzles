"""Puzzles that are played blind: one fixed list of pushes that ends at the goal from every state.

A box is a number of states and a list of pushes. A push is a dictionary {state: next state}. It is
one-to-one. Where it has no entry it is blocked and nothing happens. Every push comes with its exact
reverse. See research/observation/blind_lists.md.

    python -B lab/blind_lists.py            # the small tables of the note
    python -B lab/blind_lists.py --search 4 # all boxes with four states and two pairs of pushes
"""
import itertools
import random
import sys
from collections import deque


def both(push):
    """A push and its exact reverse."""
    back = {t: s for s, t in push.items()}
    assert len(back) == len(push)
    return [push, back]


def box(n, pushes):
    """Every push and its reverse as full tables of the next state."""
    return [[m.get(s, s) for s in range(n)] for p in pushes for m in both(p)]


def run(tables, word, s):
    for m in word:
        s = tables[m][s]
    return s


def connected(tables):
    seen, todo = {0}, [0]
    while todo:
        s = todo.pop()
        for m in tables:
            if m[s] not in seen:
                seen.add(m[s])
                todo.append(m[s])
    return len(seen) == len(tables[0])


def blind_list(tables, starts=None, goal=None):
    """A shortest list that leads all starts to one state (to the goal if it is given), or None.
    It looks through sets of states, so it can take exponential time."""
    first = frozenset(range(len(tables[0])) if starts is None else starts)
    way, todo = {first: None}, deque([first])
    while todo:
        x = todo.popleft()
        if len(x) == 1 and (goal is None or goal in x):
            word = []
            while way[x]:
                x, m = way[x]
                word.append(m)
            return word[::-1]
        for i, m in enumerate(tables):
            y = frozenset(m[s] for s in x)
            if y not in way:
                way[y] = (x, i)
                todo.append(y)
    return None


def worst(tables):
    """(pushes to some state, pushes to the worst goal) of shortest blind lists, or None."""
    n = len(tables[0])
    full = (1 << n) - 1
    seen, layer, depth, first, ends = {full}, [full], 0, None, set()
    while layer:
        for x in layer:
            if x & (x - 1) == 0:
                first = depth if first is None else first
                ends.add(x)
        if len(ends) == n:
            return first, depth
        depth, nxt = depth + 1, []
        for x in layer:
            for m in tables:
                y = 0
                for s in range(n):
                    if x >> s & 1:
                        y |= 1 << m[s]
                if y not in seen:
                    seen.add(y)
                    nxt.append(y)
        layer = nxt
    return None if first is None else (first, None)


def meeting(tables):
    """All ordered pairs that some list brings together. Polynomial time."""
    n = len(tables[0])
    before = {}
    for m in tables:
        for a in range(n):
            for b in range(n):
                before.setdefault((m[a], m[b]), []).append((a, b))
    good = {(a, a) for a in range(n)}
    todo = list(good)
    while todo:
        for p in before.get(todo.pop(), ()):
            if p not in good:
                good.add(p)
                todo.append(p)
    return good


def solvable(tables):
    """The test of pairs: some list brings all states together."""
    return len(meeting(tables)) == len(tables[0]) ** 2


def classes(tables, pairs):
    """The finest picture that identifies the given pairs and on which every push acts."""
    n = len(tables[0])
    name = list(range(n))

    def find(x):
        while name[x] != x:
            x = name[x]
        return x
    todo = list(pairs)
    while todo:
        a, b = map(find, todo.pop())
        if a == b:
            continue
        name[a] = b
        members = [s for s in range(n) if find(s) == b]
        for m in tables:
            todo += [(m[members[0]], m[s]) for s in members[1:]]
    return [find(s) for s in range(n)]


def wheel(tables):
    """The finest picture on which every push is a turn. One value means that no wheel is hidden."""
    n = len(tables[0])
    return classes(tables, [(a, b) for m in tables for a in range(n) for b in range(a) if m[a] == m[b]])


def bumps(push):
    """The states where a push is blocked after it has worked."""
    return [t for t in push.values() if t not in push]


def group_size(tables):
    """The largest number of states that one list brings together."""
    n = len(tables[0])
    best, seen, todo = 1, set(), [frozenset([s]) for s in range(n)]
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        best = max(best, len(x))
        todo += [frozenset(s for s in range(n) if m[s] in x) for m in tables]
    return best


def covering(tables):
    """First identify states that can be brought together after any pushes. Then look for two states
    whose finest common picture never brings two different members of a class together. Returns True
    if there is one. Such a box cannot be solved blind."""
    n = len(tables[0])
    good = meeting(tables)
    stable = set(good)
    while True:
        bad = {(a, b) for a, b in stable if any((m[a], m[b]) not in stable for m in tables)}
        if not bad:
            break
        stable -= bad
    for a in range(n):
        for b in range(a):
            if (a, b) not in good:
                c = classes(tables, list(stable) + [(a, b)])
                if all((x, y) not in good or (x, y) in stable
                       for x in range(n) for y in range(x) if c[x] == c[y]):
                    return True
    return False


def swap_row(n):
    """Places 0..n-1, n odd. Two pushes swap places as q -> -q-1 and q -> 1-q, one push leads from 1
    to 0 only. Szykula and Vorel: for n = 4m+1 every blind list has at least (n*n-3)/2 pushes."""
    return box(n, [{q: (-q - 1) % n for q in range(n)}, {q: (1 - q) % n for q in range(n)}, {1: 0}])


def switches_box(length, rules, target):
    """The box of the hardness proof. Switches 0..length-1 are True or False. Switch 0 stays True and
    the last one stays False. A rule (j, {i: value}) turns switch j over if all named switches i have
    the named values. Returns tables, starts(values) and the goal.

    Every switch has four places p, q, r, s and every place two colors. True is a piece on p and a
    piece of the other color on q. False is the same on r and s."""
    def at(i, place, color):
        return 8 * i + 2 * "pqrs".index(place) + color
    pushes = []
    for j, need in rules:
        assert j not in need
        move = {}
        for c in (0, 1):
            for a, b in ("pr", "rp", "qs", "sq"):
                move[at(j, a, c)] = at(j, b, c)
            for i, value in need.items():
                a, b = "rs" if value else "pq"
                move[at(i, a, c)] = at(i, b, c)
        pushes.append(move)
    last = {}
    for i, value in enumerate(target):
        flip, (a, b) = ("q", "rs") if value else ("s", "pq")
        for c in (0, 1):
            last[at(i, flip, c)] = at(i, flip, 1 - c)
            last[at(i, a, c)] = at(i, b, c)
    pushes.append(last)
    row = [(i, place) for i in range(length) for place in "pqrs"]
    pushes.append({at(*x, c): at(*y, c) for x, y in zip(row, row[1:]) for c in (0, 1)})

    def starts(values):
        return [at(i, place, c) for i, v in enumerate(values) for c, place in enumerate("pq" if v else "rs")]
    return box(8 * length, pushes), starts, at(length - 1, "s", 0)


def switch_path(rules, start, target):
    """The fewest allowed turns from one setting of the switches to another, or None."""
    way, todo = {tuple(start): 0}, deque([tuple(start)])
    while todo:
        x = todo.popleft()
        if x == tuple(target):
            return way[x]
        for j, need in rules:
            if all(x[i] == v for i, v in need.items()):
                y = x[:j] + (not x[j],) + x[j + 1:]
                if y not in way:
                    way[y] = way[x] + 1
                    todo.append(y)
    return None


def rings(k):
    """k rings on a bar, between two fixed switches. Ring j turns over if ring j-1 is on and all
    earlier rings are off. From all off to only the last one on takes 2^k - 1 turns."""
    rules = [(1, {0: True})]
    for j in range(2, k + 1):
        need = {i: False for i in range(1, j - 1)}
        need[j - 1] = True
        rules.append((j, need))
    off = [False] * (k + 1)
    return rules, [True] + off, [True] + [False] * (k - 1) + [True, False]


def injections(n):
    """All pushes on n states."""
    def grow(i, used, p):
        if i == n:
            yield dict(p)
            return
        yield from grow(i + 1, used, p)
        for t in range(n):
            if t not in used:
                p[i] = t
                yield from grow(i + 1, used | {t}, p)
                del p[i]
    return list(grow(0, frozenset(), {}))


def random_push(n, rng):
    image = rng.sample(range(n), n)
    keep = rng.random()
    return {s: t for s, t in enumerate(image) if rng.random() < keep}


def search(n):
    """All boxes with two pairs of pushes: longest shortest lists, and a test of the theorems."""
    every = injections(n)
    top, goal, hard = -1, -1, 0
    for p, q in itertools.combinations_with_replacement(every, 2):
        t = box(n, [p, q])
        if not connected(t):
            continue
        if solvable(t):
            a, b = worst(t)
            top, goal = max(top, a), max(goal, b)
        else:
            assert covering(t)
            hard += len(set(wheel(t))) == 1
    return top, goal, hard


if __name__ == "__main__":
    if "--search" in sys.argv:
        n = int(sys.argv[sys.argv.index("--search") + 1])
        print("states", n, "longest to some state, longest to the worst goal, unsolvable without wheel",
              search(n))
    else:
        for n in (5, 7, 9, 11, 13):
            print("row of swaps", n, worst(swap_row(n)), "(n*n-3)/2 =", (n * n - 3) // 2)
        for k in (1, 2, 3):
            rules, a, b = rings(k)
            tables, starts, goal = switches_box(k + 2, rules, b)
            print("rings", k, "states", len(tables[0]), "turns", switch_path(rules, a, b),
                  "blind list", len(blind_list(tables, starts(a), goal)))
