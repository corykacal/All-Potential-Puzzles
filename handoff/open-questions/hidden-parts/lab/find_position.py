"""The fewest pushes to find out where you are in a box whose layout is known.

A box is a list of pushes. A push is a tuple: entry s is the state after the push
from state s, or None when the push is blocked there. The player feels only
whether a push was blocked. Everything here is exact and meant for small boxes.

  adaptive(box, n)   worst case of the best plan that may react to answers
  preset(box, n)     length of the shortest fixed list
  there_and_back(..) worst case of finding the first state and returning to it
  separation(box,n)  the longest shortest test between two states (None if two are alike)

Run `python -B lab/find_position.py` for the tables of
research/observation/finding_the_position.md.
"""
from collections import deque
from itertools import combinations


def inverse(push):
    back = [None] * len(push)
    for s, t in enumerate(push):
        if t is not None:
            assert back[t] is None, "two states lead to one"
            back[t] = s
    return tuple(back)


def with_backs(pushes):
    box = []
    for p in pushes:
        for q in (tuple(p), inverse(p)):
            if q not in box:
                box.append(q)
    return box


def reversible(box):
    return all(inverse(p) in box for p in box)


def always_moves(box):
    """No push works and leaves the state as it was."""
    return all(t != s for p in box for s, t in enumerate(p))


def split(push, mask):
    """Possible present states after the answers blocked and worked."""
    blocked = worked = 0
    while mask:
        low = mask & -mask
        s = low.bit_length() - 1
        if push[s] is None:
            blocked |= low
        else:
            worked |= 1 << push[s]
        mask ^= low
    return blocked, worked


def adaptive(box, n, start=None):
    """Worst case of the best plan, or None when two states are alike."""
    start = (1 << n) - 1 if start is None else start
    parts = {}
    todo, seen = [start], {start}
    while todo:
        u = todo.pop()
        if u & (u - 1) == 0:
            continue
        parts[u] = [split(p, u) for p in box]
        for pair in parts[u]:
            for v in pair:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
    done = {u for u in seen if u & (u - 1) == 0}
    cost = 0
    while start not in done:
        cost += 1
        new = [u for u in parts if u not in done
               and any(a in done and b in done for a, b in parts[u])]
        if not new:
            return None
        done.update(new)
    return cost


def preset(box, n, limit=10**6):
    """Length of the shortest fixed list after which the answers tell the state."""
    first = frozenset([(1 << n) - 1]) if n > 1 else frozenset()
    seen, queue = {first}, deque([(first, 0)])
    while queue:
        blocks, d = queue.popleft()
        if not blocks:
            return d
        for p in box:
            new = set()
            for u in blocks:
                new.update(v for v in split(p, u) if v & (v - 1))
            new = frozenset(new)
            if new not in seen:
                seen.add(new)
                if len(seen) > limit:
                    raise MemoryError("too many cases")
                queue.append((new, d + 1))
    return None


def distances(box, n):
    table = []
    for s in range(n):
        d, queue = {s: 0}, deque([s])
        while queue:
            u = queue.popleft()
            for p in box:
                v = p[u]
                if v is not None and v not in d:
                    d[v] = d[u] + 1
                    queue.append(v)
        table.append(d)
    return table


def there_and_back(box, n):
    """Worst case of a plan that ends in the state in which it began."""
    far = distances(box, n)
    start = frozenset((s, s) for s in range(n))
    parts, todo, seen = {}, [start], {start}
    while todo:
        u = todo.pop()
        if len(u) < 2:
            continue
        parts[u] = []
        for p in box:
            a = frozenset((s, o) for s, o in u if p[s] is None)
            b = frozenset((p[s], o) for s, o in u if p[s] is not None)
            parts[u].append((a, b))
            for v in (a, b):
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
    value = {u: (max((far[s][o] for s, o in u), default=0)) for u in seen if len(u) < 2}
    cost = 0
    done = set()
    while start not in done:
        cost += 1
        done = {u for u, c in value.items() if c < cost}
        new = [u for u in parts if u not in value and any(a in done and b in done for a, b in parts[u])]
        for u in new:
            value[u] = cost
        if start in value:
            return value[start]
        if not new and cost > max(value.values()) + 1:
            return None
    return value[start]


def separation(box, n):
    """Longest shortest test between two different states, None if two are alike."""
    label, rounds = [0] * n, 0
    while True:
        keys = [(label[s],) + tuple((p[s] is None, label[s if p[s] is None else p[s]]) for p in box)
                for s in range(n)]
        names = {k: i for i, k in enumerate(sorted(set(keys)))}
        new = [names[k] for k in keys]
        if len(names) == len(set(label)):
            return rounds if len(names) == n else None
        label, rounds = new, rounds + 1


# Families

def swaps(n):
    """States 0..n-1. One test is blocked only at 0. Push i swaps i-1 and i. All else works in place."""
    box = [(None,) + tuple(range(1, n))]
    for i in range(1, n):
        p = list(range(n))
        p[i - 1], p[i] = i, i - 1
        box.append(tuple(p))
    return box


def few_pushes(n, d):
    """d >= 3 pushes: a test at 0, d-3 private swaps near 0, then two pushes that take turns."""
    m = d - 3
    box = [(None,) + tuple(range(1, n))]
    for i in range(1, m + 1):
        p = list(range(n))
        p[i - 1], p[i] = i, i - 1
        box.append(tuple(p))
    for parity in (0, 1):
        p = list(range(n))
        for i in range(m + parity, n - 1, 2):
            p[i], p[i + 1] = i + 1, i
        box.append(tuple(p))
    return box


def always_moving(n):
    """Levels of two states (three on the top level if n is odd). Every working push moves."""
    levels = [[2 * i, 2 * i + 1] for i in range(n // 2)]
    if n % 2:
        levels[-1].append(n - 1)
    turn = [None] * n
    for lev in levels:
        for a, b in zip(lev, lev[1:] + lev[:1]):
            turn[a] = b
    test = list(turn)
    test[0] = None                       # the other states of level 0 still lead on
    pushes = [test]
    for low, high in zip(levels, levels[1:]):
        p = list(turn)
        p[low[-1]], p[high[-1]] = turn[high[-1]], turn[low[-1]]
        pushes.append(p)
    return with_backs(pushes)


def row(n):
    return with_backs([tuple(range(1, n)) + (None,)])


def one_sided_row(n):
    """Two pushes, each its own take-back. Only state 0 ever blocks. The far end works in place."""
    a, b = list(range(n)), list(range(n))
    for i in range(0, n - 1, 2):
        a[i], a[i + 1] = i + 1, i
    for i in range(1, n - 1, 2):
        b[i], b[i + 1] = i + 1, i
    b[0] = None
    return [tuple(a), tuple(b)]


def side_by_side(box1, n1, box2, n2):
    """State (s, t) has number s * n2 + t. Each push concerns one box."""
    out = [tuple(None if p[s] is None else p[s] * n2 + t for s in range(n1) for t in range(n2)) for p in box1]
    out += [tuple(None if p[t] is None else s * n2 + p[t] for s in range(n1) for t in range(n2)) for p in box2]
    return out


def slider_chain(k):
    """k sliders in a ring. Slider i+1 can move only when slider i is pushed in."""
    return [tuple(s ^ (1 << ((i + 1) % k)) if s >> i & 1 else None for s in range(2 ** k)) for i in range(k)]


def own_levers(n, edges):
    """A ring in a maze where every corridor has its own lever."""
    box = []
    for u, v in edges:
        p = [None] * n
        p[u], p[v] = v, u
        box.append(tuple(p))
    return box


def matching(n, edges):
    best = 0
    for k in range(n // 2, 0, -1):
        for c in combinations(edges, k):
            if len({x for e in c for x in e}) == 2 * k:
                return k
    return best


def tests_only(n, sets):
    """Every push works in place on a set and is blocked elsewhere. This is a game of yes-or-no questions."""
    return [tuple(s if s in t else None for s in range(n)) for t in sets]


def main():
    print("swaps: N, adaptive, preset, N(N-1)/2, longest test")
    for n in range(2, 9):
        b = swaps(n)
        print(n, adaptive(b, n), preset(b, n), n * (n - 1) // 2, separation(b, n))
    print("every working push moves: N, adaptive, lower bound floor(N^2/4)")
    for n in range(4, 11):
        b = always_moving(n)
        assert reversible(b) and always_moves(b)
        print(n, adaptive(b, n), n * n // 4)
    print("few pushes: N, d, adaptive, lower bound (d-2)(N-1)-(d-3)(d-2)/2")
    for n in range(4, 11):
        print(n, [(d, adaptive(few_pushes(n, d), n), (d - 2) * (n - 1) - (d - 3) * (d - 2) // 2) for d in range(3, n + 1)])
    print("row: N, adaptive, preset, there and back")
    for n in range(2, 9):
        print(n, adaptive(row(n), n), preset(row(n), n), there_and_back(row(n), n))
    print("one sided row: N, longest test, adaptive, preset")
    for n in range(2, 10):
        b = one_sided_row(n)
        print(n, separation(b, n), adaptive(b, n), preset(b, n))
    print("slider chain: k, adaptive, preset")
    for k in range(2, 5):
        print(k, adaptive(slider_chain(k), 2 ** k), preset(slider_chain(k), 2 ** k))


if __name__ == "__main__":
    main()
