"""Exact cyclic costs and certified rate intervals for rational convex gates."""
from fractions import Fraction as F
from itertools import product

if __package__:
    from .convex_words import Gate, mixture, simplex
else:
    from convex_words import Gate, mixture, simplex


def _size(g):
    if len(g.prices) != 1 or len(g.windows) < 2:
        raise ValueError("Need a single meter and at least two openings")
    return len(g.windows)


def defect(g):
    _size(g)
    return 2 * max(sum(x * t for x, t in zip(p, g.prices[0]))
                   for w in g.windows for p in w)


def close(w, k):
    """Close a reduced block with at most one extra crossing."""
    if w[0] != w[-1]:
        return w
    return w + (1 if w[0] != 1 else k,)


def cyclic(g, word):
    """Return optimum mean travel and one pose per crossing for one closed lap."""
    k = _size(g)
    w = tuple(word)
    if (not w or any(type(i) is not int or not 1 <= i <= k for i in w)
            or any(a == b for a, b in zip(w, w[1:] + w[:1]))):
        raise ValueError("Use a nonempty cyclically reduced word")
    windows = [g.windows[i-1] for i in w]
    start = sum(map(len, windows))
    size = start + g.d * len(w)
    poses, rows = mixture(windows, size)
    for t, (a, b) in enumerate(zip(poses, poses[1:] + poses[:1])):
        for j, (x, y) in enumerate(zip(a, b)):
            for sign in (1, -1):
                row = [0] * size
                for i, c in x.items():
                    row[i] = sign * c
                for i, c in y.items():
                    row[i] = -sign * c
                row[start + t*g.d + j] = -1
                rows.append((row, 0))
    tolls = g.prices[0] * len(w)
    result = simplex(rows, [0]*start + [-t for t in tolls])
    path = tuple(tuple(sum(result[i]*v for i, v in coord.items()) for coord in pose)
                 for pose in poses)
    cost = sum(abs(x-y) * t for a, b in zip(path, path[1:] + path[:1])
               for x, y, t in zip(a, b, g.prices[0]))
    if cost != sum(x*t for x, t in zip(result[start:], tolls)):
        raise ArithmeticError("LP and cyclic replay disagree")
    return g.rail[0] + cost / len(w), path


def reduced(k, n):
    if n < 1:
        raise ValueError("Horizon must be positive")
    for head in range(k):
        for jumps in product(range(1, k), repeat=n-1):
            w = [head]
            for jump in jumps:
                w.append((w[-1] + jump) % k)
            yield tuple(i+1 for i in w)


def samples(gates, n):
    """Generate vertices for an inner polytope. Error <= 2*defect(g)/n per axis."""
    if not gates or len(set(map(_size, gates))) != 1:
        raise ValueError("Need devices with a common alphabet")
    k = len(gates[0].windows)
    for w in reduced(k, n):
        lap = close(w, k)
        yield lap, tuple(cyclic(g, lap)[0] for g in gates)


def discrepancy(g, h, n):
    """Bracket worst absolute normalized gap asymptotically and over all completions."""
    low, lap = max((abs(a-b), w) for w, (a, b) in samples([g, h], n))
    error = 2 * (defect(g) + defect(h))
    high = low + error / n
    best, route = max((abs(g.solve(w)['costs'][0] - h.solve(w)['costs'][0]) / m, w)
                      for m in range(1, n+1, 2)
                      for w in reduced(len(g.windows), m))
    tail = high + (error + 2 * abs(g.rail[0] - h.rail[0])) / (n+1)
    return {'limsup': (low, high), 'all': (max(low, best), max(best, tail)),
            'lap': lap, 'route': route, 'finite': best}


if __name__ == '__main__':
    a = Gate([[(1,)], [(2,)], [(3,)]], [(1,)], [1])
    b = Gate([[(1,)], [(3,)], [(2,)]], [(1,)], [1])
    for word, pair in samples((a, b), 2):
        if word[0] < word[1]:
            print(word, tuple(map(str, pair)))
    print(discrepancy(a, b, 3))
