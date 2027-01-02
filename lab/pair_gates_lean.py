#!/usr/bin/env python3
"""List all poses of small machines whose general theorems are proved in Lean.

The functions arrows, arms and relay copy the definitions of the same names in proofs/. For each
machine the three conditions of exactness are tested directly. The board test finds the least
number of switches between any two houses on every labeled graph of the given size.
"""
import argparse
from collections import deque
from itertools import combinations, product


def minus(a, b):
    """Subtraction of natural numbers as in Lean."""
    return max(0, a - b)


def arrows(k):
    """k visible bars, no hidden bar (proofs/ArrowChain.lean)."""
    top = [minus(3, minus(2, i)) if i + 1 < k else minus(2, minus(2, i)) for i in range(k)]

    def ok(i, j, a, b):
        if not (i + 1 < k and a + minus(2, i) == 2):
            return True
        return not (j == i + 1 and b + minus(2, j) == 1) and not (j == i + 2 and b + minus(2, j) == 0)
    return top, ok, list(range(k)), lambda v, a: a == top[v]


def arms(k, m):
    """k switches with two positions, then m hidden bars in two teams (proofs/HiddenTeams.lean)."""
    def peak(b):
        return minus(5 if b + 2 < m else 4, minus(2, b // 2))
    top = [1] * k + [peak(b) for b in range(m)]

    def ok(i, j, a, x):
        if j < k:
            return True
        c = j - k
        if i < k:
            if x == 0 and not m + c // 2 < k:
                return False
            return a != 0 or (not (i == c and x == peak(c)) and not (i == m + c // 2 and x == 0))
        b = i - k
        if b % 2 != c % 2:
            return not (a == 1 and x == 1)
        if a + minus(2, b // 2) != 4:
            return True
        return not (c // 2 == b // 2 + 1 and x + minus(2, c // 2) == 3) and not (c // 2 == b // 2 + 2 and x == 2)
    return top, ok, list(range(k)), lambda v, a: a == 1


def poses(top, ok):
    """All legal poses, built bar by bar."""
    out = [()]
    for j, height in enumerate(top):
        out = [p + (b,) for p in out for b in range(height + 1)
               if all(ok(i, j, p[i], b) and ok(j, i, b, p[i]) for i in range(j))]
    return out


def steps(p, legal):
    for i in range(len(p)):
        for d in (-1, 1):
            q = p[:i] + (p[i] + d,) + p[i + 1:]
            if q in legal:
                yield i, q


def exact(machine, rule):
    """Test the three conditions. Return the number of poses."""
    top, ok, bars, on = machine
    read = lambda p: tuple(on(v, p[i]) for v, i in enumerate(bars))
    groups = {}
    legal = set(poses(top, ok))
    for p in legal:
        groups.setdefault(read(p), set()).add(p)
    allowed = {s for s in product((False, True), repeat=len(bars)) if rule(s)}
    assert set(groups) == allowed, 'the settings that occur are not the allowed ones'
    exits = set()
    for s, group in groups.items():
        start = next(iter(group))
        seen, queue = {start}, deque([start])
        while queue:
            for _, q in steps(queue.popleft(), group):
                if q not in seen:
                    seen.add(q)
                    queue.append(q)
        assert seen == group, ('a setting is not connected', s)
        for p in group:
            exits |= {(s, read(q)) for _, q in steps(p, legal) if read(q) != s}
    for s in allowed:
        for v in range(len(s)):
            t = s[:v] + (not s[v],) + s[v + 1:]
            assert t not in allowed or (s, t) in exits, ('a single change is missing', s, t)
    return len(legal)


def distances(n, edges):
    near = [{i} for i in range(n)]
    for a, b in edges:
        near[a].add(b)
        near[b].add(a)
    table = []
    for i in range(n):
        d, queue = {i: 0}, deque([i])
        while queue:
            x = queue.popleft()
            for y in near[x] - set(d):
                d[y] = d[x] + 1
                queue.append(y)
        table.append(d)
    return near, table


def board(n, edges):
    """Compare the least number of switches on the board with 2d+2 for all pairs of houses."""
    near, table = distances(n, edges)
    mask = [sum(1 << j for j in near[i]) for i in range(n)]
    common = [(1 << n) - 1] * (1 << n)
    for s in range(1, 1 << n):
        common[s] = common[s & (s - 1)] & mask[(s & -s).bit_length() - 1]
    for i in range(n):
        start = (1 << i, 1 << i)
        cost, queue = {start: 0}, deque([start])
        while queue:
            upper, lower = state = queue.popleft()
            for v in range(n):
                for new in ((upper ^ 1 << v, lower), (upper, lower ^ 1 << v)):
                    if all(new) and not new[1] & ~common[new[0]] and new not in cost:
                        cost[new] = cost[state] + 1
                        queue.append(new)
        for j in range(n):
            d = table[i].get(j)
            want = None if d is None else 2 * d + 2 if d else 0
            assert cost.get((1 << j, 1 << j)) == want, ('wrong price', edges, i, j)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--switches', type=int, default=6, help='largest number of switches')
    parser.add_argument('--houses', type=int, default=4, help='largest graph on the board')
    args = parser.parse_args()
    for k in range(2, args.switches + 1):
        machine = arrows(k)
        assert sum(t + 1 for t in machine[0]) == 4 * k - 4 and max(machine[0]) <= 3
        print(f'arrow chain, {k} bars, {4 * k - 4} positions: exact, {exact(machine, any)} poses')
    for k in range(3, args.switches + 1):
        m = (2 * k + 2) // 3
        print(f'two teams, {k} switches, {m} hidden bars: exact, {exact(arms(k, m), any)} poses')
    for n in range(1, args.houses + 1):
        pairs = list(combinations(range(n), 2))
        for choice in range(1 << len(pairs)):
            board(n, [e for i, e in enumerate(pairs) if choice >> i & 1])
        print(f'board, all {1 << len(pairs)} labeled graphs on {n} houses: price 2d+2')


if __name__ == '__main__':
    main()
