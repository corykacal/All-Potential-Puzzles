#!/usr/bin/env python3
"""Small machines against the theorems of HiddenBar.lean, StudBounds.lean and SafeMoves.lean.

The proofs do not use this program. It tries to break the statements on machines that are listed in full:

  removal     a hidden bar with two positions is taken out of random exact machines
  one bar     the same removal with a single other bar, where it fails
  studs       every drawing of studs on three bars, and the least number of studs found
  alike       the three-bar machine for "never all three alike" with six studs and ten positions
  greedy      random machines with two positions per bar, and random corner contacts

    python -B lab/test_bar_steps.py
"""
from collections import deque
from itertools import combinations, product
import random


def legal(tops, ok):
    n = len(tops)
    return {p for p in product(*(range(t + 1) for t in tops))
            if all(ok(i, j, p[i], p[j]) for i in range(n) for j in range(n) if i != j)}


def steps(p):
    for i, a in enumerate(p):
        for b in (a - 1, a + 1):
            yield i, p[:i] + (b,) + p[i + 1:]


def reached(start, inside):
    seen, todo = {start: 0}, deque([start])
    while todo:
        p = todo.popleft()
        for _, q in steps(p):
            if q in inside and q not in seen:
                seen[q] = seen[p] + 1
                todo.append(q)
    return seen


def exact(poses, read, rule):
    """The three conditions of the shared model."""
    fibres = {}
    for p in poses:
        fibres.setdefault(read(p), set()).add(p)
    if set(fibres) != set(rule):
        return False
    if any(len(reached(next(iter(f)), f)) != len(f) for f in fibres.values()):
        return False
    shown = {(read(p), read(q)) for p in poses for _, q in steps(p) if q in poses}
    return all((s, t) in shown for s in rule for t in rule if sum(a != b for a, b in zip(s, t)) == 1)


def removal(rounds, rng):
    """Random machines, the hidden bar is the last one. Returns the number of exact machines tried."""
    hits = lost = 0
    for _ in range(rounds):
        n = rng.choice((2, 3))
        tops = [rng.randint(1, 2) for _ in range(n)] + [1]
        cut = [rng.randint(1, t) for t in tops[:n]]
        bad = set()
        density = rng.choice((.05, .1, .2))
        for i, j in combinations(range(n + 1), 2):
            for a, b in product(range(tops[i] + 1), range(tops[j] + 1)):
                if rng.random() < (density if j < n else 2 * density):
                    bad |= {(i, j, a, b), (j, i, b, a)}
        poses = legal(tops, lambda i, j, a, b: (i, j, a, b) not in bad)
        read = lambda p: tuple(int(p[v] >= cut[v]) for v in range(n))
        rule = {read(p) for p in poses}
        if not rule or not exact(poses, read, rule):
            continue
        hits += 1

        def ok(i, j, a, b):
            return (i, j, a, b) not in bad and any(
                (i, n, a, c) not in bad and (j, n, b, c) not in bad for c in range(2))
        less = legal(tops[:n], ok)
        assert less == {p[:n] for p in poses}
        assert exact(less, read, rule)
        lost += len(poses) != len(less)
    return hits, lost


def one_bar():
    """One visible bar that is pinned to its on position by the hidden bar."""
    poses = legal([1, 1], lambda i, j, a, b: (i != 0 or a == 1) and (j != 0 or b == 1))
    assert exact(poses, lambda p: (p[0],), {(1,)})
    assert not exact(legal([1], None), lambda p: (p[0],), {(1,)})


def least_studs(off):
    """The fewest studs between off positions of a lock on three bars with these numbers of off positions.
    Uses only that all off is impossible and that every two bars can be off together."""
    points = [(i, x) for i, n in enumerate(off) for x in range(n)]
    cells = [(s, t) for s, t in combinations(points, 2) if s[0] != t[0]]
    for size in range(len(cells) + 1):
        for studs in combinations(cells, size):
            bad = set(studs)
            free = lambda *c: all((s, t) not in bad for s, t in combinations(c, 2))
            rows = [[(i, x) for x in range(n)] for i, n in enumerate(off)]
            if any(free(*c) for c in product(*rows)):
                continue
            if all(any(free(*c) for c in product(*pair)) for pair in combinations(rows, 2)):
                return size
    return None


def alike():
    """Off is 0 for x and 0, 1 for y and z. Six studs, as in the note."""
    tops, cut = [1, 3, 3], [1, 2, 2]
    studs = [(0, 1, 0, 0), (0, 2, 0, 0), (0, 1, 1, 3), (0, 2, 1, 3), (1, 2, 1, 1), (1, 2, 2, 2)]
    bad = set(studs) | {(j, i, b, a) for i, j, a, b in studs}
    poses = legal(tops, lambda i, j, a, b: (i, j, a, b) not in bad)
    read = lambda p: tuple(int(p[v] >= cut[v]) for v in range(3))
    assert exact(poses, read, set(product((0, 1), repeat=3)) - {(0, 0, 0), (1, 1, 1)})
    assert len(studs) == 6 and sum(t + 1 for t in tops) == 10


def greedy(rounds, rng, corners):
    """Distances, helpful moves and majorities on random machines."""
    pairs = 0
    for _ in range(rounds):
        n = rng.choice((3, 4))
        tops = [rng.randint(1, 3) if corners else 1 for _ in range(n)]
        rules = []
        for _ in range(rng.randint(2, 7)):
            i, j = rng.sample(range(n), 2)
            rules.append((i, j, rng.random() < .5, rng.random() < .5, rng.randint(0, tops[i]), rng.randint(0, tops[j])))
        beyond = lambda up, a, x: x >= a if up else x <= a
        ok = lambda i, j, x, y: not any(r[0] == i and r[1] == j and beyond(r[2], r[4], x) and beyond(r[3], r[5], y)
                                        for r in rules)
        poses = legal(tops, ok)
        for p in rng.sample(sorted(poses), min(4, len(poses))):
            far = reached(p, poses)
            for q, d in far.items():
                assert d == sum(abs(a - b) for a, b in zip(p, q))
                back = reached(q, poses)
                helpful = [r for i, r in steps(p) if r in poses and abs(r[i] - q[i]) < abs(p[i] - q[i])]
                assert all(back[r] == d - 1 for r in helpful)
                assert helpful or p == q
                pairs += 1
        for p, q, r in product(rng.sample(sorted(poses), min(4, len(poses))), repeat=3):
            assert tuple(sorted(c)[1] for c in zip(p, q, r)) in poses
    return pairs


if __name__ == '__main__':
    rng = random.Random(7)
    hits, lost = removal(12000, rng)
    assert hits > 200 and lost > 50
    print(f'removal: {hits} exact machines with a hidden two-position bar stay exact without it')
    one_bar()
    print('one other bar: the removal fails, as stated')
    for off in ((1, 2, 2), (2, 2, 2), (1, 2, 3), (2, 2, 3)):
        found = least_studs(off)
        assert found is not None and found >= sum(off) - 2
        print(f'studs: off positions {off}, bound {sum(off) - 2}, least found {found}')
    assert least_studs((1, 1, 2)) == 2
    print('studs: off positions (1, 1, 2) need two studs, so only the moves exclude two bars with one off position')
    alike()
    print('alike: six studs and ten positions are attained')
    print('greedy: two positions per bar,', greedy(150, rng, False), 'pairs of poses')
    print('greedy: corner contacts,', greedy(150, rng, True), 'pairs of poses')
