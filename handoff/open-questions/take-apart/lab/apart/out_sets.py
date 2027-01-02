"""Out-set families on a few parts: how many there are and how many lanes they need.

`python3 -B count.py` lists every union-closed family with the empty set on n <= 4 labelled parts,
counts those that are antimatroids, those in which every part can leave, checks that some part is in at
least half of the sets, and finds the largest number of smallest sets around one part. With `--play` it
plays the box of lanes of OutSets.lean for every family on n <= 3 parts, or --sample families on 4
parts with tighter lanes, by breadth-first search over all states, with moves of groups and with moves
of single parts, and compares the sets of gone parts with the family."""
import argparse, itertools, random, time
from collections import deque


def families(n):
    """All union-closed families with the empty set, as frozensets of bit masks."""
    out = {frozenset([0])}
    for s in range(1, 1 << n):
        new = set()
        for f in out:                       # add s and everything it forces among larger numbers
            new.add(f)
            g = set(f) | {a | s for a in f}
            new.add(frozenset(g))
        out = new
    return out


def brute(n):
    """The same by testing every set of sets, for n <= 3."""
    c = set()
    subs = range(1, 1 << n)
    for k in range(1 << ((1 << n) - 1)):
        f = {0} | {s for s in subs if k >> (s - 1) & 1}
        if all(a | b in f for a in f for b in f):
            c.add(frozenset(f))
    return c


def drops(f):
    return all(s == 0 or any(s >> p & 1 and s & ~(1 << p) in f for p in range(s.bit_length()))
               for s in f)


def smallest(f, p):
    """Smallest members that contain p."""
    w = [s for s in f if s >> p & 1]
    return [s for s in w if not any(t != s and t & s == t for t in w)]


def classes(fs, n):
    seen = set()
    for f in fs:
        seen.add(min(tuple(sorted(sum(1 << q[i] for i in range(n) if s >> i & 1) for s in f))
                     for q in itertools.permutations(range(n))))
    return len(seen)


def play(n, lanes, N, single):
    """Out-sets of the box of lanes. lanes[p] = list of masks that lane 1, 2, ... of p needs."""
    m = max([len(l) for l in lanes] + [0])
    W = 2 * m * n + 1
    X = [[i * (W + p) for i in range(m + 1)] for p in range(n)]
    L = m * (W + n)
    at = [{x: i for i, x in enumerate(X[p])} for p in range(n)]

    def room(p, d):
        x, y, z = d
        if z == -1:
            return y == 0 and 0 <= x <= L
        if z == 0:
            return y == 0 and x in at[p]
        return z == 1 and y >= 0 and 1 <= at[p].get(x, 0) <= len(lanes[p])

    bad = {(p, q): {X[p][i + 1] - X[q][j] for i, a in enumerate(lanes[p]) if a >> q & 1
                    for j in range(m + 1)} for p in range(n) for q in range(n) if p != q}

    def clash(p, q, a, b):
        x, y, z = a[0] - b[0], a[1] - b[1], a[2] - b[2]
        return z == 2 and y == 0 or (y, z) in ((0, 1), (1, 0)) and x in bad[p, q]

    units = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    start = tuple((0, 0, 0) for _ in range(n))
    seen, todo, outs = {start}, deque([start]), {0}
    while todo:
        s = todo.popleft()
        here = [p for p in range(n) if s[p]]
        groups = [(p,) for p in here] if single else \
            [g for k in range(1, len(here) + 1) for g in itertools.combinations(here, k)]
        for u in units:
            ok = {}
            for p in here:
                d = (s[p][0] + u[0], s[p][1] + u[1], s[p][2] + u[2])
                if room(p, d):
                    ok[p] = d
            for g in groups:
                if any(p not in ok for p in g):
                    continue
                t = list(s)
                for p in g:
                    t[p] = ok[p]
                if any(clash(p, q, t[p], t[q]) or clash(q, p, t[q], t[p])
                       for p in g for q in here if q not in g):
                    continue
                for p in g:
                    if t[p][1] >= N:
                        t[p] = None
                t = tuple(t)
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
                    outs.add(sum(1 << p for p in range(n) if t[p] is None))
    return outs, len(seen)


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('--play', type=int, default=0, metavar='N', help='play the boxes for n <= N parts')
    a = a.parse_args()
    for n in range(5):
        fs = families(n)
        if n <= 3:
            assert fs == brute(n)
        anti = [f for f in fs if drops(f)]
        full = (1 << n) - 1
        ok = all(any(2 * sum(s >> p & 1 for s in f) >= len(f) for p in range(n))
                 for f in fs if len(f) > 1)
        lanes = max([len(smallest(f, p)) for f in fs for p in range(n)] + [0])
        print(f'n={n}: families {len(fs)} (up to names {classes(fs, n)}), all can leave '
              f'{sum(full in f for f in fs)}, one at a time {len(anti)}, both '
              f'{sum(full in f for f in anti)}, most smallest sets {lanes}, half rule {ok}')
    for n in range(1, a.play + 1):
        t0, big, k = time.time(), 0, 0
        for f in families(n):
            group = [smallest(f, p) for p in range(n)]
            o, c = play(n, group, 2, False)
            assert o == f, (f, o)
            k, big = k + 1, max(big, c)
            if drops(f):
                one = [[s for s in f if not s >> p & 1 and s | 1 << p in f] for p in range(n)]
                one = [[s for s in l if not any(t != s and t & s == t for t in l)] for l in one]
                for single in (False, True):
                    o, c = play(n, one, 2, single)
                    assert o == f, (f, o, single)
                    k, big = k + 1, max(big, c)
        print(f'n={n}: played {k} boxes, at most {big} states, all out-sets as predicted, '
              f'{time.time() - t0:.0f} s')


if __name__ == '__main__':
    main()
