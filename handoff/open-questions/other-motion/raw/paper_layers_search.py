"""Small exhaustive checks for folded strips. All claims are finite checks."""
from itertools import permutations, product, combinations
from collections import defaultdict


def between(a, x, b):
    return min(a, b) < x < max(a, b)


def crosses(a, b, c, d):
    """Arcs a-b and c-d on one side cross."""
    return between(a, c, b) != between(a, d, b)


def strip_ok(h, first=0, last=0):
    """h[i] is the height of square i. Crease i joins i and i+1 and lies on side i%2.
    first and last say that the end square is long and passes the other border."""
    n = len(h)
    for i, j in combinations(range(n - 1), 2):
        if (i - j) % 2 == 0 and crosses(h[i], h[i + 1], h[j], h[j + 1]):
            return False
    if first and any(between(h[i], h[0], h[i + 1]) for i in range(1, n - 1, 2)):
        return False
    if last and any(between(h[i], h[n - 1], h[i + 1]) for i in range(n - 3, -1, -2)):
        return False
    return True


def ring_ok(h):
    n = len(h)
    return n % 2 == 0 and not any(
        (i - j) % 2 == 0 and crosses(h[i], h[(i + 1) % n], h[j], h[(j + 1) % n])
        for i, j in combinations(range(n), 2))


def turns(h):
    return tuple((1 if h[i] < h[i + 1] else -1) * (-1) ** i for i in range(len(h) - 1))


def swaps(states):
    """Pairs of legal orders that differ for one pair of squares."""
    out = []
    for h in states:
        at = {v: i for i, v in enumerate(h)}
        for v in range(len(h) - 1):
            g = list(h)
            a, b = at[v], at[v + 1]
            g[a], g[b] = v + 1, v
            if tuple(g) in states:
                out.append((h, tuple(g), min(a, b), max(a, b)))
    return out


def parts(states, edges):
    up = {s: s for s in states}

    def find(s):
        while up[s] != s:
            up[s] = up[up[s]]
            s = up[s]
        return s
    for e in edges:
        up[find(e[0])] = find(e[1])
    groups = defaultdict(list)
    for s in states:
        groups[find(s)].append(s)
    return list(groups.values())


if __name__ == "__main__":
    for n in range(1, 9):
        S = {h for h in permutations(range(n)) if strip_ok(h)}
        E = swaps(S)
        who = sorted({(a, b) for _, _, a, b in E})
        P = parts(S, E)
        print("strip", n, "states", len(S), "swapping pairs", who, "pieces", len(P),
              "largest", max(map(len, P)), "directions", len({turns(h) for h in S}))
    for n in (2, 4, 6, 8):
        S = {h for h in permutations(range(n)) if ring_ok(h)}
        print("ring", n, "states", len(S), "single swaps", len(swaps(S)))
    for k in range(0, 7):
        n = k + 2
        S = {h for h in permutations(range(n)) if strip_ok(h, 1, 1)}
        D = {turns(h) for h in S}
        want = {t for t in product((1, -1), repeat=k + 1) if abs(sum(t)) <= 1}
        top = all(sum(turns(h)) == (0 if k % 2 else (1 if h[0] > h[-1] else -1)) for h in S)
        print("long ends", k, "states", len(S), "directions", len(D), "balanced", D == want, top)
