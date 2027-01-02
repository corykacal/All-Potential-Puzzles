"""Census of halfway words of the one-exit slider and exact prices of their constant-label plays.

Checks two things used in research/departure/one_exit_model.md:
1. the number of words with a low and b high turns is binomial(a+b, a), at least price 5+3a+5b;
2. the constant-label play of each word on a bare slider has exactly the price in Lemma 1.
It does not check the lower bound in Lemma 1 and computes no homology. Runs in about a second.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb

def words(a, b):
    return [w for w in product("LH", repeat=a + b) if w.count("L") == a]

def pose(x, q, y, h=None):
    """One lane, label (1-y, y) with reading y; on the slider (q=0) pass the reading h."""
    if q == 0:
        return (x, q, Q(0), Q(0), h, 1 - h)
    w, p = 2 * min(q, 1 - q), min(Q(1), 2 * (1 - q))
    return (x, q, w * (1 - y), w * y, p * y, p * (1 - y))

def play(word, ys, theta):
    half, one = Q(1, 2), Q(1)
    path = [pose(one, 0, None, theta), pose(Q(0), 0, None, theta),
            pose(Q(0), 0, None, ys[0]), pose(Q(0), half, ys[0])]
    for turn, y, y2 in zip(word, ys, ys[1:]):
        if turn == "L":
            path += [pose(Q(0), 0, None, y), pose(Q(0), 0, None, y2)]
        else:
            path += [pose(Q(0), one, y)]
        path += [pose(Q(0), half, y2)]
    return path + [pose(Q(0), one, ys[-1])]

def price(path):
    # every piece is linear in these coordinates, so the corner differences give the variation
    return sum(abs(s - t) for p, r in zip(path, path[1:]) for s, t in zip(p, r))

def formula(word, ys, theta):
    low = sum(2 * abs(y - z) for t, y, z in zip(word, ys, ys[1:]) if t == "L")
    return 5 + 3 * word.count("L") + 5 * word.count("H") + 2 * abs(ys[0] - theta) + low

if __name__ == "__main__":
    for a in range(5):
        for b in range(4):
            assert len(words(a, b)) == comb(a + b, a)
    grid, n = [Q(i, 4) for i in range(5)], 0
    for theta in (Q(1, 2), Q(3, 4), Q(1)):
        for a, b in product(range(3), repeat=2):
            if a + b > 3:
                continue
            for word in words(a, b):
                for ys in product(grid, repeat=a + b + 1):
                    assert price(play(word, ys, theta)) == formula(word, ys, theta)
                    n += 1
    print("plays checked:", n)
    for e in range(0, 12):
        print(e, ["".join(w) or "-" for a in range(5) for b in range(4)
                  if 3 * a + 5 * b == e for w in words(a, b)])
