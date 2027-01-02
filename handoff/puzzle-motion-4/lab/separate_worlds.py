"""Separate pieces of machines whose bars block each other only in pairs.

A machine is (places, bad): places[i] is the number of places of bar i, and bad is a set of
(i, a, j, b) with i < j that may not occur together, or (i, a, i, a) for a place that is closed.
Statements and proofs: research/bars/separate_worlds.md.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def legal(places, bad):
    """All legal poses, straight from the list of forbidden pairs."""
    n = len(places)
    return [p for p in product(*map(range, places))
            if not any((i, p[i], j, p[j]) in bad for i in range(n) for j in range(i, n))]


def pieces(poses):
    """Connected pieces under moves of one bar by one place."""
    left, out = set(poses), []
    while left:
        part = [left.pop()]
        for p in part:
            for i in range(len(p)):
                for d in (-1, 1):
                    q = p[:i] + (p[i] + d,) + p[i + 1:]
                    if q in left:
                        left.discard(q)
                        part.append(q)
        out.append(sorted(part))
    return sorted(out)


def from_poses(places, poses):
    """Forbid every pair of places that no given pose shows."""
    n = len(places)
    seen = {(i, p[i], j, p[j]) for p in poses for i in range(n) for j in range(i, n)}
    return {(i, a, j, b) for i in range(n) for j in range(i, n)
            for a in range(places[i]) for b in range(places[j])
            if (i != j or a == b) and (i, a, j, b) not in seen}


def chessboards(n, k):
    """Pairs of bars on one color of a chessboard, a last single bar on every other place."""
    bad = {(i, a, i + 1, b) for i in range(0, n - 1, 2) for a in range(k) for b in range(k)
           if (a + b) % 2}
    if n % 2:
        bad |= {(n - 1, a, n - 1, a) for a in range(1, k, 2)}
    return [k] * n, bad


def most(n, k):
    """Value of the chessboards: the largest number of pieces if k is even or n is at most 4."""
    return ((k * k + 1) // 2) ** (n // 2) * ((k + 1) // 2) ** (n % 2)


def ring(places, bad, p, q):
    """For two-place bars: a play from p to q, or a ring of waiting bars that rules it out."""
    def blocks(i, a, j, b):
        return ((i, a, j, b) if i < j else (j, b, i, a)) in bad
    p, play = list(p), [tuple(p)]
    while True:
        away = [i for i in range(len(p)) if p[i] != q[i]]
        if not away:
            return 'play', play
        wait = {i: next((j for j in away if j != i and blocks(i, q[i], j, p[j])), None) for i in away}
        free = [i for i in away if wait[i] is None]
        if free:
            p[free[0]] = q[free[0]]
            play.append(tuple(p))
            continue
        walk = [away[0]]
        while wait[walk[-1]] not in walk:
            walk.append(wait[walk[-1]])
        return 'ring', walk[walk.index(wait[walk[-1]]):]


def cover(n, m):
    """Weights u[j, r] of the boxes with j bars on two neighboring places and r bars fixed at an odd
    place, for k = 2m+1. Values 2^(j//2) add up to the bound."""
    u, v = (m + 1) ** 2, m * m - 1
    if n == 2:
        return {(0, 2): 1, (1, 0): u, (1, 1): v}
    if n == 4:
        return {(0, 4): 1, (1, 0): 2 * u, (1, 3): 2 * v, (3, 0): u * (m * m + 2 * m - 1),
                (3, 1): u * (m - 1) ** 2}
    raise ValueError(n)


def cover_bound(n, m):
    """Check that every pose is covered at least once and return the bound."""
    w = cover(n, m)
    assert all(x >= 0 for x in w.values())
    for s in range(n + 1):
        assert sum(x * comb(j, s - r) for (j, r), x in w.items() if 0 <= s - r <= j) >= \
            comb(n, s) * m ** s * (m + 1) ** (n - s)
    return sum(x * 2 ** (j // 2) for (j, r), x in w.items())


def three_bars(m):
    """The numbers in the proof for three bars of 2m+1 places: weights around a pose with s odd places,
    bound L, weight mu of an even line."""
    u3, u1 = m * m * (m + 1), (m + 1) * (2 * m + 1)
    around = [Fraction(u3 * comb(3, s) + u1 * comb(1, s), comb(3, s) * m ** s * (m + 1) ** (3 - s))
              for s in range(4)]
    return around, 2 * u3 + u1, Fraction(u1, 3 * (m + 1) ** 2)


def simple_bound(n, k):
    """Every odd k: cut each bar into pairs of neighbors and one single place."""
    m = k // 2
    return sum(comb(n, j) * m ** j * 2 ** (j // 2) for j in range(n + 1))


def cut_off(n, k):
    """The all-out pose is alone and as many other poses as possible are legal."""
    return [k] * n, {(0, 0, i, 1) for i in range(1, n)} | {(0, 1, 1, 0)}


def cut_off_poses(n, k):
    return k ** n - k ** (n - 1) - k ** (n - 2) + (k - 1) ** (n - 1)


def poses(words):
    return sorted(tuple(map(int, w)) for w in words.split())


# Three coins. The ten poses show every allowed pair of places, and 000 is legal but out of reach.
TEN = poses('200 201 211 111 112 012 002 121 120 020')
# Four coins, two halves of eleven poses. In each half every coin visits all three places.
HALVES = (poses('0000 1000 1010 2010 0001 0101 2011 2021 0102 1102 1202'),
          poses('1200 1210 2210 2211 0021 0121 2221 0122 1122 1222 2222'))


if __name__ == '__main__':
    for k in range(2, 8):
        print(k, 'places:', *[most(n, k) for n in range(1, 7)])
